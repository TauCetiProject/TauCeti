/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Place.Idempotent
public import TauCeti.NumberTheory.Quaternion.Adelic.Character
import TauCeti.Topology.Algebra.RestrictedProduct.Box

/-!
# The components of an adelic quaternion

Let `F` be a number field, `a, b ∈ Fˣ` and `D = ℍ[F,a,b]`. This file describes `D(𝔸_F)`, modelled as
`ℍ[𝔸_F,a,b]`, place by place. A quaternion over the adele ring is determined by its components in
the algebras `ℍ[F_v,a,b]` over the completions, and a family of components that are integral at
almost all finite places arises from an adelic quaternion. In the other direction, the local points
at a place embed in the adelic points by the component `1` at every other place.

## Main definitions

* `TauCeti.QuaternionAlgebra.evalInfinitePlace`, `TauCeti.QuaternionAlgebra.evalFinitePlace`: the
  component at an infinite and at a finite place, as ring homomorphisms.
* `TauCeti.QuaternionAlgebra.finitePart`: the finite part of an adelic quaternion.
* `TauCeti.QuaternionAlgebra.infinitePlaceEmbedding`,
  `TauCeti.QuaternionAlgebra.finitePlaceEmbedding`: the embeddings of the local points, as
  homomorphisms of monoids.

## Main results

* `TauCeti.QuaternionAlgebra.ext_evalPlace`, `TauCeti.QuaternionAlgebra.exists_evalPlace_eq`,
  `TauCeti.QuaternionAlgebra.exists_units_evalPlace_eq`: adelic quaternions are determined by their
  components, and families of components that are integral at almost all places can be glued.
* `TauCeti.QuaternionAlgebra.mul_unitsMap_finitePlaceEmbedding_mul_inv`: an adelic unit conjugates
  the embedded local points through its component.
* `TauCeti.QuaternionAlgebra.exists_box_subset_of_mem_nhds`: neighbourhoods contain boxes.
-/

public section

open Filter IsDedekindDomain NumberField Topology
open scoped Quaternion NumberField.AdeleRing
open _root_.QuaternionAlgebra

namespace TauCeti.QuaternionAlgebra

variable {F : Type*} [Field F] [NumberField F] (a b : Fˣ)

/-- The component at an infinite place `w` of an adelic quaternion. -/
noncomputable def evalInfinitePlace (w : InfinitePlace F) :
    ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b] →+*
      ℍ[w.Completion,algebraMap F _ (a : F),algebraMap F _ (b : F)] :=
  map _ 0 _ ((AdeleRing.infiniteProj F w).toAlgHom : 𝔸[F] →+* w.Completion)
    (AlgHom.commutes _ _) (map_zero _) (AlgHom.commutes _ _)

/-- The component at a finite place `v` of an adelic quaternion. -/
noncomputable def evalFinitePlace (v : HeightOneSpectrum (𝓞 F)) :
    ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b] →+*
      ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)] :=
  map _ 0 _ ((AdeleRing.proj F v).toAlgHom : 𝔸[F] →+* v.adicCompletion F)
    (AlgHom.commutes _ _) (map_zero _) (AlgHom.commutes _ _)

/-- The finite part of an adelic quaternion, a quaternion over the finite adele ring. -/
noncomputable def finitePart :
    ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b] →+*
      ℍ[FiniteAdeleRing (𝓞 F) F,algebraMap F _ (a : F),algebraMap F _ (b : F)] :=
  map _ 0 _ (RingHom.snd (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)) rfl (map_zero _) rfl

variable {a b}

/-- The coordinates of the component at `w` are the components of the coordinates. -/
@[simp]
theorem equivTuple_evalInfinitePlace (w : InfinitePlace F)
    (x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]) (k : Fin 4) :
    equivTuple _ _ _ (evalInfinitePlace a b w x) k = (equivTuple _ _ _ x k).1 w := by
  fin_cases k
  · exact (re_map ..).trans (AdeleRing.infiniteProj_apply ..)
  · exact (imI_map ..).trans (AdeleRing.infiniteProj_apply ..)
  · exact (imJ_map ..).trans (AdeleRing.infiniteProj_apply ..)
  · exact (imK_map ..).trans (AdeleRing.infiniteProj_apply ..)

/-- The coordinates of the component at `v` are the components of the coordinates. -/
@[simp]
theorem equivTuple_evalFinitePlace (v : HeightOneSpectrum (𝓞 F))
    (x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]) (k : Fin 4) :
    equivTuple _ _ _ (evalFinitePlace a b v x) k = (equivTuple _ _ _ x k).2 v := by
  fin_cases k
  · exact (re_map ..).trans (AdeleRing.proj_apply ..)
  · exact (imI_map ..).trans (AdeleRing.proj_apply ..)
  · exact (imJ_map ..).trans (AdeleRing.proj_apply ..)
  · exact (imK_map ..).trans (AdeleRing.proj_apply ..)

/-- The coordinates of the finite part are the finite parts of the coordinates. -/
@[simp]
theorem equivTuple_finitePart (x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]) (k : Fin 4) :
    equivTuple _ _ _ (finitePart a b x) k = (equivTuple _ _ _ x k).2 := by
  fin_cases k
  · exact re_map ..
  · exact imI_map ..
  · exact imJ_map ..
  · exact imK_map ..

/-- The reduced norm of the finite part is the finite part of the reduced norm. -/
@[simp]
theorem normForm_finitePart (x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]) :
    normForm _ 0 _ (finitePart a b x) = (normForm _ 0 _ x).2 :=
  normForm_map ..

/-- Every unit of reduced norm `1` over the finite adeles is the finite part of an adelic unit of
reduced norm `1`. -/
theorem exists_unitsMap_finitePart_eq
    {x : ℍ[FiniteAdeleRing (𝓞 F) F,algebraMap F _ (a : F),algebraMap F _ (b : F)]ˣ}
    (hx : normForm _ 0 _ x.val = 1) :
    ∃ y : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ,
      Units.map (finitePart a b).toMonoidHom y = x ∧ normForm _ 0 _ y.val = 1 := by
  let σ : ℍ[FiniteAdeleRing (𝓞 F) F,algebraMap F _ (a : F),algebraMap F _ (b : F)] →*
      ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b] :=
    extendByOne _ 0 _ (RingHom.snd (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))
      (AddMonoidHom.inr _ _) (fun _ _ ↦ Prod.ext (mul_zero _).symm rfl) (fun _ ↦ rfl) rfl
      (map_zero _) rfl
  refine ⟨Units.map σ x, Units.ext (map_extendByOne ..), (normForm_extendByOne ..).trans ?_⟩
  rw [hx, add_sub_cancel]

/-- An adelic quaternion is determined by its components. -/
theorem ext_evalPlace {x y : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]}
    (hinf : ∀ w, evalInfinitePlace a b w x = evalInfinitePlace a b w y)
    (hfin : ∀ v, evalFinitePlace a b v x = evalFinitePlace a b v y) : x = y := by
  refine (equivTuple _ _ _).injective (funext fun k ↦ AdeleRing.ext (fun w ↦ ?_) fun v ↦ ?_)
  · rw [← equivTuple_evalInfinitePlace, hinf, equivTuple_evalInfinitePlace]
  · rw [← equivTuple_evalFinitePlace, hfin, equivTuple_evalFinitePlace]

/-- An adelic quaternion has integral coordinates at almost all finite places. -/
theorem eventually_forall_equivTuple_evalFinitePlace_mem
    (y : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]) :
    ∀ᶠ v in cofinite, ∀ k, equivTuple _ _ _ (evalFinitePlace a b v y) k ∈
      v.adicCompletionIntegers F := by
  simp only [equivTuple_evalFinitePlace]
  exact eventually_all.2 fun k ↦ (equivTuple _ _ _ y k).2.eventually

/-- A family of local quaternions, almost all with integral coordinates, comes from an adelic
quaternion. -/
theorem exists_evalPlace_eq
    (x : ∀ w : InfinitePlace F, ℍ[w.Completion,algebraMap F _ (a : F),algebraMap F _ (b : F)])
    (y : ∀ v : HeightOneSpectrum (𝓞 F),
      ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)])
    (hy : ∀ᶠ v in cofinite, ∀ k, equivTuple _ _ _ (y v) k ∈ v.adicCompletionIntegers F) :
    ∃ z : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b],
      (∀ w, evalInfinitePlace a b w z = x w) ∧ ∀ v, evalFinitePlace a b v z = y v := by
  let f (k : Fin 4) : FiniteAdeleRing (𝓞 F) F :=
    RestrictedProduct.mk (fun v ↦ equivTuple _ _ _ (y v) k) (hy.mono fun v hv ↦ hv k)
  refine ⟨(equivTuple _ _ _).symm fun k ↦ (fun w ↦ equivTuple _ _ _ (x w) k, f k),
    fun w ↦ (equivTuple _ _ _).injective (funext fun k ↦ ?_),
    fun v ↦ (equivTuple _ _ _).injective (funext fun k ↦ ?_)⟩
  · rw [equivTuple_evalInfinitePlace, Equiv.apply_symm_apply]
  · rw [equivTuple_evalFinitePlace, Equiv.apply_symm_apply]
    rfl

/-- A family of units of the local quaternion algebras, almost all with integral coordinates
together with their inverses, comes from an adelic unit. -/
theorem exists_units_evalPlace_eq
    (x : ∀ w : InfinitePlace F, ℍ[w.Completion,algebraMap F _ (a : F),algebraMap F _ (b : F)]ˣ)
    (y : ∀ v : HeightOneSpectrum (𝓞 F),
      ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)]ˣ)
    (hy : ∀ᶠ v in cofinite, ∀ k, equivTuple _ _ _ (y v).val k ∈ v.adicCompletionIntegers F)
    (hy' : ∀ᶠ v in cofinite, ∀ k, equivTuple _ _ _ (y v)⁻¹.val k ∈ v.adicCompletionIntegers F) :
    ∃ z : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ,
      (∀ w, Units.map (evalInfinitePlace a b w).toMonoidHom z = x w) ∧
        ∀ v, Units.map (evalFinitePlace a b v).toMonoidHom z = y v := by
  obtain ⟨z, hz, hz'⟩ := exists_evalPlace_eq (fun w ↦ (x w).val) (fun v ↦ (y v).val) hy
  obtain ⟨t, ht, ht'⟩ := exists_evalPlace_eq (fun w ↦ (x w)⁻¹.val) (fun v ↦ (y v)⁻¹.val) hy'
  exact ⟨⟨z, t, ext_evalPlace (by simp [hz, ht]) (by simp [hz', ht']),
    ext_evalPlace (by simp [hz, ht]) (by simp [hz', ht'])⟩,
    fun w ↦ Units.ext (hz w), fun v ↦ Units.ext (hz' v)⟩

variable (a b)

/-- **The embedding of the local points at a finite place** `v`: the adelic quaternion with
component `x` at `v` and `1` at every other place. It is a homomorphism of monoids; on units it is
the inclusion `D(F_v)ˣ → D(𝔸_F)ˣ`. -/
noncomputable def finitePlaceEmbedding (v : HeightOneSpectrum (𝓞 F)) :
    ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)] →*
      ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b] :=
  extendByOne _ 0 _ ((AdeleRing.proj F v).toAlgHom : 𝔸[F] →+* v.adicCompletion F)
    (AdeleRing.single F v) (AdeleRing.single_proj_mul v) (AdeleRing.proj_single v)
    (AlgHom.commutes _ _) (map_zero _) (AlgHom.commutes _ _)

/-- **The embedding of the local points at an infinite place** `w`: the adelic quaternion with
component `x` at `w` and `1` at every other place. It is a homomorphism of monoids. -/
noncomputable def infinitePlaceEmbedding (w : InfinitePlace F) :
    ℍ[w.Completion,algebraMap F _ (a : F),algebraMap F _ (b : F)] →*
      ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b] :=
  extendByOne _ 0 _ ((AdeleRing.infiniteProj F w).toAlgHom : 𝔸[F] →+* w.Completion)
    (AdeleRing.infiniteSingle F w) (AdeleRing.infiniteSingle_infiniteProj_mul w)
    (AdeleRing.infiniteProj_infiniteSingle w)
    (AlgHom.commutes _ _) (map_zero _) (AlgHom.commutes _ _)

variable {a b}

/-- The component at `v` of the embedding at `v`. -/
@[simp]
theorem evalFinitePlace_finitePlaceEmbedding (v : HeightOneSpectrum (𝓞 F))
    (x : ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)]) :
    evalFinitePlace a b v (finitePlaceEmbedding a b v x) = x :=
  map_extendByOne ..

/-- The component at `w` of the embedding at `w`. -/
@[simp]
theorem evalInfinitePlace_infinitePlaceEmbedding (w : InfinitePlace F)
    (x : ℍ[w.Completion,algebraMap F _ (a : F),algebraMap F _ (b : F)]) :
    evalInfinitePlace a b w (infinitePlaceEmbedding a b w x) = x :=
  map_extendByOne ..

/-- The embedding at a finite place is `1` at the infinite places. -/
@[simp]
theorem evalInfinitePlace_finitePlaceEmbedding (w : InfinitePlace F) (v : HeightOneSpectrum (𝓞 F))
    (x : ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)]) :
    evalInfinitePlace a b w (finitePlaceEmbedding a b v x) = 1 :=
  map_extendByOne_eq_one _ _ _ _ _ _ (fun y ↦ by simp) _ _ _ _

/-- The embedding at a finite place is `1` at the other finite places. -/
theorem evalFinitePlace_finitePlaceEmbedding_of_ne {u v : HeightOneSpectrum (𝓞 F)} (h : u ≠ v)
    (x : ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)]) :
    evalFinitePlace a b u (finitePlaceEmbedding a b v x) = 1 :=
  map_extendByOne_eq_one _ _ _ _ _ _
    (fun y ↦ by simp [FiniteAdeleRing.single_apply_of_ne h]) _ _ _ _

/-- Embedding the component at `v` of `x` gives the cut of `x` along the idempotent at `v`. -/
@[simp]
theorem finitePlaceEmbedding_evalFinitePlace (v : HeightOneSpectrum (𝓞 F))
    (x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]) :
    finitePlaceEmbedding a b v (evalFinitePlace a b v x) =
      ((AdeleRing.orthogonalIdempotents_placeIdempotent F).idem (.inr v)).cut x := by
  refine (extendByOne_map ..).trans ?_
  simp only [IsIdempotentElem.cut_apply, AddMonoidHom.coe_ofClass, AdeleRing.single_apply,
    AdeleRing.placeIdempotent_inr]

/-- Embedding the component at `w` of `x` gives the cut of `x` along the idempotent at `w`. -/
@[simp]
theorem infinitePlaceEmbedding_evalInfinitePlace (w : InfinitePlace F)
    (x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]) :
    infinitePlaceEmbedding a b w (evalInfinitePlace a b w x) =
      ((AdeleRing.orthogonalIdempotents_placeIdempotent F).idem (.inl w)).cut x := by
  classical
  refine (extendByOne_map ..).trans ?_
  simp only [IsIdempotentElem.cut_apply, AddMonoidHom.coe_ofClass, AdeleRing.infiniteSingle_apply,
    AdeleRing.placeIdempotent_inl]

/-- The component at `w` of a rational quaternion. -/
@[simp]
theorem evalInfinitePlace_map (w : InfinitePlace F) (y : ℍ[F,(a : F),(b : F)]) :
    evalInfinitePlace a b w (map (a : F) 0 (b : F) (algebraMap F 𝔸[F]) rfl (map_zero _) rfl y) =
      map (a : F) 0 (b : F) (algebraMap F w.Completion) rfl (map_zero _) rfl y := by
  refine (equivTuple _ _ _).injective (funext fun k ↦ ?_)
  rw [equivTuple_evalInfinitePlace, ← AdeleRing.infiniteProj_apply]
  fin_cases k
  · exact (congrArg _ (re_map ..)).trans ((AlgHomClass.commutes _ _).trans (re_map ..).symm)
  · exact (congrArg _ (imI_map ..)).trans ((AlgHomClass.commutes _ _).trans (imI_map ..).symm)
  · exact (congrArg _ (imJ_map ..)).trans ((AlgHomClass.commutes _ _).trans (imJ_map ..).symm)
  · exact (congrArg _ (imK_map ..)).trans ((AlgHomClass.commutes _ _).trans (imK_map ..).symm)

/-- The component at `v` of a rational quaternion. -/
@[simp]
theorem evalFinitePlace_map (v : HeightOneSpectrum (𝓞 F)) (y : ℍ[F,(a : F),(b : F)]) :
    evalFinitePlace a b v (map (a : F) 0 (b : F) (algebraMap F 𝔸[F]) rfl (map_zero _) rfl y) =
      map (a : F) 0 (b : F) (algebraMap F (v.adicCompletion F)) rfl (map_zero _) rfl y := by
  refine (equivTuple _ _ _).injective (funext fun k ↦ ?_)
  rw [equivTuple_evalFinitePlace, ← AdeleRing.proj_apply]
  fin_cases k
  · exact (congrArg _ (re_map ..)).trans ((AlgHomClass.commutes _ _).trans (re_map ..).symm)
  · exact (congrArg _ (imI_map ..)).trans ((AlgHomClass.commutes _ _).trans (imI_map ..).symm)
  · exact (congrArg _ (imJ_map ..)).trans ((AlgHomClass.commutes _ _).trans (imJ_map ..).symm)
  · exact (congrArg _ (imK_map ..)).trans ((AlgHomClass.commutes _ _).trans (imK_map ..).symm)

/-- The component at `w` of a rational unit. -/
theorem evalInfinitePlace_adelicUnitEmbedding (w : InfinitePlace F) (y : ℍ[F,(a : F),(b : F)]ˣ) :
    evalInfinitePlace a b w (adelicUnitEmbedding a b y) =
      map (a : F) 0 (b : F) (algebraMap F w.Completion) rfl (map_zero _) rfl y := by
  rw [coe_adelicUnitEmbedding, evalInfinitePlace_map]

/-- The component at `v` of a rational unit. -/
theorem evalFinitePlace_adelicUnitEmbedding (v : HeightOneSpectrum (𝓞 F))
    (y : ℍ[F,(a : F),(b : F)]ˣ) :
    evalFinitePlace a b v (adelicUnitEmbedding a b y) =
      map (a : F) 0 (b : F) (algebraMap F (v.adicCompletion F)) rfl (map_zero _) rfl y := by
  rw [coe_adelicUnitEmbedding, evalFinitePlace_map]

/-- An adelic quaternion has reduced norm `1` exactly when all its components do. -/
theorem normForm_eq_one_iff_forall_evalPlace
    {x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]} :
    normForm _ 0 _ x = 1 ↔ (∀ w, normForm _ 0 _ (evalInfinitePlace a b w x) = 1) ∧
      ∀ v, normForm _ 0 _ (evalFinitePlace a b v x) = 1 := by
  have h1 (w) : normForm _ 0 _ (evalInfinitePlace a b w x) = (normForm _ 0 _ x).1 w :=
    (normForm_map ..).trans (AdeleRing.infiniteProj_apply ..)
  have h2 (v) : normForm _ 0 _ (evalFinitePlace a b v x) = (normForm _ 0 _ x).2 v :=
    (normForm_map ..).trans (AdeleRing.proj_apply ..)
  simp only [h1, h2]
  exact ⟨fun h ↦ by simp [h], fun h ↦ AdeleRing.ext (by simpa using h.1) (by simpa using h.2)⟩

/-- Conjugating the embedding at a finite place by an adelic unit conjugates by its component. -/
theorem mul_unitsMap_finitePlaceEmbedding_mul_inv (v : HeightOneSpectrum (𝓞 F))
    (g : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ)
    (d : ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)]ˣ) :
    g * Units.map (finitePlaceEmbedding a b v) d * g⁻¹ =
      Units.map (finitePlaceEmbedding a b v) (Units.map (evalFinitePlace a b v).toMonoidHom g * d *
        (Units.map (evalFinitePlace a b v).toMonoidHom g)⁻¹) := by
  rw [mul_inv_eq_iff_eq_mul]
  refine Units.ext (mul_extendByOne _ _ _ _ _ ?_)
  exact congrArg Units.val
    (inv_mul_cancel_right (Units.map (evalFinitePlace a b v).toMonoidHom g * d) _).symm

/-- Conjugating the embedding at an infinite place by an adelic unit conjugates by its component. -/
theorem mul_unitsMap_infinitePlaceEmbedding_mul_inv (w : InfinitePlace F)
    (g : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ)
    (d : ℍ[w.Completion,algebraMap F _ (a : F),algebraMap F _ (b : F)]ˣ) :
    g * Units.map (infinitePlaceEmbedding a b w) d * g⁻¹ =
      Units.map (infinitePlaceEmbedding a b w) (Units.map (evalInfinitePlace a b w).toMonoidHom g *
        d * (Units.map (evalInfinitePlace a b w).toMonoidHom g)⁻¹) := by
  rw [mul_inv_eq_iff_eq_mul]
  refine Units.ext (mul_extendByOne _ _ _ _ _ ?_)
  exact congrArg Units.val
    (inv_mul_cancel_right (Units.map (evalInfinitePlace a b w).toMonoidHom g * d) _).symm

/-- The adelic units normalize the image of a normal subgroup of the local units at a finite
place. -/
instance normal_map_unitsMap_finitePlaceEmbedding (v : HeightOneSpectrum (𝓞 F))
    (N : Subgroup ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)]ˣ)
    [N.Normal] : (N.map (Units.map (finitePlaceEmbedding a b v))).Normal where
  conj_mem := by
    rintro _ ⟨d, hd, rfl⟩ g
    exact ⟨_, (‹N.Normal›).conj_mem d hd _,
      (mul_unitsMap_finitePlaceEmbedding_mul_inv v g d).symm⟩

/-- The adelic units normalize the image of a normal subgroup of the local units at an infinite
place. -/
instance normal_map_unitsMap_infinitePlaceEmbedding (w : InfinitePlace F)
    (N : Subgroup ℍ[w.Completion,algebraMap F _ (a : F),algebraMap F _ (b : F)]ˣ)
    [N.Normal] : (N.map (Units.map (infinitePlaceEmbedding a b w))).Normal where
  conj_mem := by
    rintro _ ⟨d, hd, rfl⟩ g
    exact ⟨_, (‹N.Normal›).conj_mem d hd _,
      (mul_unitsMap_infinitePlaceEmbedding_mul_inv w g d).symm⟩

/-- The embedding at a finite place preserves reduced norm `1`. -/
theorem normForm_finitePlaceEmbedding_eq_one {v : HeightOneSpectrum (𝓞 F)}
    {x : ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)]}
    (hx : normForm _ 0 _ x = 1) : normForm _ 0 _ (finitePlaceEmbedding a b v x) = 1 := by
  refine (normForm_extendByOne ..).trans ?_
  rw [hx, add_sub_cancel]

/-- The embedding at an infinite place preserves reduced norm `1`. -/
theorem normForm_infinitePlaceEmbedding_eq_one {w : InfinitePlace F}
    {x : ℍ[w.Completion,algebraMap F _ (a : F),algebraMap F _ (b : F)]}
    (hx : normForm _ 0 _ x = 1) : normForm _ 0 _ (infinitePlaceEmbedding a b w x) = 1 := by
  refine (normForm_extendByOne ..).trans ?_
  rw [hx, add_sub_cancel]

variable [TopologicalSpace ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]]
  [IsModuleTopology 𝔸[F] ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]]

/-- The embedding at a finite place is continuous for the module topologies. -/
theorem continuous_finitePlaceEmbedding (v : HeightOneSpectrum (𝓞 F))
    [TopologicalSpace ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)]]
    [IsModuleTopology (v.adicCompletion F)
      ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)]] :
    Continuous (finitePlaceEmbedding a b v) :=
  continuous_extendByOne _ _ _ _ _ _ _ _ (AdeleRing.single F v).continuous

/-- The embedding at an infinite place is continuous for the module topologies. -/
theorem continuous_infinitePlaceEmbedding (w : InfinitePlace F)
    [TopologicalSpace ℍ[w.Completion,algebraMap F _ (a : F),algebraMap F _ (b : F)]]
    [IsModuleTopology w.Completion
      ℍ[w.Completion,algebraMap F _ (a : F),algebraMap F _ (b : F)]] :
    Continuous (infinitePlaceEmbedding a b w) :=
  continuous_extendByOne _ _ _ _ _ _ _ _ (AdeleRing.infiniteSingle F w).continuous

/-- Taking the finite part is continuous for the module topologies. -/
theorem continuous_finitePart
    [TopologicalSpace ℍ[FiniteAdeleRing (𝓞 F) F,algebraMap F _ (a : F),algebraMap F _ (b : F)]]
    [IsModuleTopology (FiniteAdeleRing (𝓞 F) F)
      ℍ[FiniteAdeleRing (𝓞 F) F,algebraMap F _ (a : F),algebraMap F _ (b : F)]] :
    Continuous (finitePart a b) :=
  have := _root_.QuaternionAlgebra.isTopologicalRing (algebraMap F (FiniteAdeleRing (𝓞 F) F) a) 0
    (algebraMap F (FiniteAdeleRing (𝓞 F) F) b)
  continuous_map _ _ _ _ _ _ _ continuous_snd

/-- A neighbourhood of an adelic quaternion contains a product of neighbourhoods of the coordinates
of its components, equal to the local integers at almost all places. -/
theorem exists_box_subset_of_mem_nhds {x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]}
    {V : Set ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]} (hV : V ∈ 𝓝 x) :
    ∃ (A : ∀ w : InfinitePlace F, Fin 4 → Set w.Completion)
      (B : ∀ v : HeightOneSpectrum (𝓞 F), Fin 4 → Set (v.adicCompletion F)),
      (∀ w k, A w k ∈ 𝓝 (equivTuple _ _ _ (evalInfinitePlace a b w x) k)) ∧
      (∀ v k, B v k ∈ 𝓝 (equivTuple _ _ _ (evalFinitePlace a b v x) k)) ∧
      (∀ᶠ v in cofinite, ∀ k, B v k = v.adicCompletionIntegers F) ∧
      ∀ y, (∀ w k, equivTuple _ _ _ (evalInfinitePlace a b w y) k ∈ A w k) →
        (∀ v k, equivTuple _ _ _ (evalFinitePlace a b v y) k ∈ B v k) → y ∈ V := by
  rw [(isHomeomorph_equivTuple _ _ _).isInducing.nhds_eq_comap, nhds_pi, mem_comap] at hV
  obtain ⟨W, hW, hWV⟩ := hV
  obtain ⟨I, -, t, ht, htW⟩ := mem_pi.1 hW
  choose A B hA hB hBv hAB using fun k ↦ AdeleRing.exists_box_subset_of_mem_nhds (ht k)
  refine ⟨fun w k ↦ A k w, fun v k ↦ B k v, fun w k ↦ ?_, fun v k ↦ ?_, eventually_all.2 hBv,
    fun y hy hy' ↦ hWV (htW fun k _ ↦ hAB k _ (fun w ↦ ?_) fun v ↦ ?_)⟩
  · simpa using hA k w
  · simpa using hB k v
  · simpa using hy w k
  · simpa using hy' v k

end TauCeti.QuaternionAlgebra
