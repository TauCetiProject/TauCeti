/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Quaternion.RestrictedProduct
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Place.Idempotent
public import TauCeti.NumberTheory.Quaternion.Adelic.Character
import TauCeti.Topology.Algebra.Algebra.Idempotent.Cut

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
* `TauCeti.QuaternionAlgebra.normForm_evalInfinitePlace`,
  `TauCeti.QuaternionAlgebra.normForm_evalFinitePlace`,
  `TauCeti.QuaternionAlgebra.normForm_finitePart`: the reduced norms of the components. The lemmas
  `reducedTrace_*` are the analogues for the reduced trace.
* `TauCeti.QuaternionAlgebra.normForm_finitePlaceEmbedding`,
  `TauCeti.QuaternionAlgebra.normForm_infinitePlaceEmbedding`: the reduced norm of an embedded local
  point. The lemmas `reducedTrace_*` are again the analogues for the reduced trace.
* `TauCeti.QuaternionAlgebra.equivTuple_evalRestrictedProduct_finitePart`: the component at a finite
  place is the component of the finite part as a quaternion over a restricted product
  (`TauCeti.QuaternionAlgebra.evalRestrictedProduct`).
* `TauCeti.QuaternionAlgebra.map_proj_finitePart`: the finite part has the same components at the
  finite places.
* `TauCeti.QuaternionAlgebra.mul_unitsMap_finitePlaceEmbedding_mul_inv`,
  `TauCeti.QuaternionAlgebra.mul_unitsMap_infinitePlaceEmbedding_mul_inv`: an adelic unit conjugates
  the embedded local points through its component.
* `TauCeti.QuaternionAlgebra.ker_units_map_normFormMonoidHom_le_of_forall_place`: a closed subgroup
  containing the local points of reduced norm `1` at every place contains the adelic ones.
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
    (by simp) (map_zero _) (by simp)

/-- The component at a finite place `v` of an adelic quaternion. -/
noncomputable def evalFinitePlace (v : HeightOneSpectrum (𝓞 F)) :
    ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b] →+*
      ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)] :=
  map _ 0 _ ((AdeleRing.proj F v).toAlgHom : 𝔸[F] →+* v.adicCompletion F)
    (by simp) (map_zero _) (by simp)

/-- The finite part of an adelic quaternion, a quaternion over the finite adele ring. -/
noncomputable def finitePart :
    ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b] →+*
      ℍ[FiniteAdeleRing (𝓞 F) F,algebraMap F _ (a : F),algebraMap F _ (b : F)] :=
  map _ 0 _ (RingHom.snd (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F) : 𝔸[F] →+* _)
    (by rw [RingHom.coe_snd, AdeleRing.algebraMap_snd_def]) (map_zero _)
    (by rw [RingHom.coe_snd, AdeleRing.algebraMap_snd_def])

variable {a b}

@[simp]
theorem re_evalInfinitePlace (w : InfinitePlace F)
    (x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]) :
    (evalInfinitePlace a b w x).re = x.re.1 w := by
  rw [evalInfinitePlace, re_map]
  simp

@[simp]
theorem imI_evalInfinitePlace (w : InfinitePlace F)
    (x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]) :
    (evalInfinitePlace a b w x).imI = x.imI.1 w := by
  rw [evalInfinitePlace, imI_map]
  simp

@[simp]
theorem imJ_evalInfinitePlace (w : InfinitePlace F)
    (x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]) :
    (evalInfinitePlace a b w x).imJ = x.imJ.1 w := by
  rw [evalInfinitePlace, imJ_map]
  simp

@[simp]
theorem imK_evalInfinitePlace (w : InfinitePlace F)
    (x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]) :
    (evalInfinitePlace a b w x).imK = x.imK.1 w := by
  rw [evalInfinitePlace, imK_map]
  simp

@[simp]
theorem re_evalFinitePlace (v : HeightOneSpectrum (𝓞 F))
    (x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]) :
    (evalFinitePlace a b v x).re = x.re.2 v := by
  rw [evalFinitePlace, re_map]
  simp

@[simp]
theorem imI_evalFinitePlace (v : HeightOneSpectrum (𝓞 F))
    (x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]) :
    (evalFinitePlace a b v x).imI = x.imI.2 v := by
  rw [evalFinitePlace, imI_map]
  simp

@[simp]
theorem imJ_evalFinitePlace (v : HeightOneSpectrum (𝓞 F))
    (x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]) :
    (evalFinitePlace a b v x).imJ = x.imJ.2 v := by
  rw [evalFinitePlace, imJ_map]
  simp

@[simp]
theorem imK_evalFinitePlace (v : HeightOneSpectrum (𝓞 F))
    (x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]) :
    (evalFinitePlace a b v x).imK = x.imK.2 v := by
  rw [evalFinitePlace, imK_map]
  simp

@[simp]
theorem re_finitePart (x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]) :
    (finitePart a b x).re = x.re.2 := by
  rw [finitePart, re_map, RingHom.coe_snd]

@[simp]
theorem imI_finitePart (x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]) :
    (finitePart a b x).imI = x.imI.2 := by
  rw [finitePart, imI_map, RingHom.coe_snd]

@[simp]
theorem imJ_finitePart (x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]) :
    (finitePart a b x).imJ = x.imJ.2 := by
  rw [finitePart, imJ_map, RingHom.coe_snd]

@[simp]
theorem imK_finitePart (x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]) :
    (finitePart a b x).imK = x.imK.2 := by
  rw [finitePart, imK_map, RingHom.coe_snd]

/-- The coordinates of the component at `w` are the components of the coordinates. -/
@[simp]
theorem equivTuple_evalInfinitePlace (w : InfinitePlace F)
    (x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]) (k : Fin 4) :
    equivTuple _ _ _ (evalInfinitePlace a b w x) k = (equivTuple _ _ _ x k).1 w := by
  rw [evalInfinitePlace, equivTuple_map]
  simp

/-- The coordinates of the component at `v` are the components of the coordinates. -/
@[simp]
theorem equivTuple_evalFinitePlace (v : HeightOneSpectrum (𝓞 F))
    (x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]) (k : Fin 4) :
    equivTuple _ _ _ (evalFinitePlace a b v x) k = (equivTuple _ _ _ x k).2 v := by
  rw [evalFinitePlace, equivTuple_map]
  simp

/-- The coordinates of the finite part are the finite parts of the coordinates. -/
@[simp]
theorem equivTuple_finitePart (x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]) (k : Fin 4) :
    equivTuple _ _ _ (finitePart a b x) k = (equivTuple _ _ _ x k).2 := by
  rw [finitePart, equivTuple_map, RingHom.coe_snd]

/-- The reduced trace of the component at `w` is the component of the reduced trace. -/
@[simp]
theorem reducedTrace_evalInfinitePlace (w : InfinitePlace F)
    (x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]) :
    reducedTrace _ 0 _ (evalInfinitePlace a b w x) = (reducedTrace _ 0 _ x).1 w := by
  rw [evalInfinitePlace, reducedTrace_map]
  simp

/-- The reduced trace of the component at `v` is the component of the reduced trace. -/
@[simp]
theorem reducedTrace_evalFinitePlace (v : HeightOneSpectrum (𝓞 F))
    (x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]) :
    reducedTrace _ 0 _ (evalFinitePlace a b v x) = (reducedTrace _ 0 _ x).2 v := by
  rw [evalFinitePlace, reducedTrace_map]
  simp

/-- The reduced trace of the finite part is the finite part of the reduced trace. -/
@[simp]
theorem reducedTrace_finitePart (x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]) :
    reducedTrace _ 0 _ (finitePart a b x) = (reducedTrace _ 0 _ x).2 := by
  rw [finitePart, reducedTrace_map, RingHom.coe_snd]

/-- The reduced norm of the component at `w` is the component of the reduced norm. -/
@[simp]
theorem normForm_evalInfinitePlace (w : InfinitePlace F)
    (x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]) :
    normForm _ 0 _ (evalInfinitePlace a b w x) = (normForm _ 0 _ x).1 w := by
  rw [evalInfinitePlace, normForm_map]
  simp

/-- The reduced norm of the component at `v` is the component of the reduced norm. -/
@[simp]
theorem normForm_evalFinitePlace (v : HeightOneSpectrum (𝓞 F))
    (x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]) :
    normForm _ 0 _ (evalFinitePlace a b v x) = (normForm _ 0 _ x).2 v := by
  rw [evalFinitePlace, normForm_map]
  simp

/-- The reduced norm of the finite part is the finite part of the reduced norm. -/
@[simp]
theorem normForm_finitePart (x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]) :
    normForm _ 0 _ (finitePart a b x) = (normForm _ 0 _ x).2 := by
  rw [finitePart, normForm_map, RingHom.coe_snd]

/-- Every unit of reduced norm `1` over the finite adeles is the finite part of an adelic unit of
reduced norm `1`. -/
theorem exists_unitsMap_finitePart_eq
    {x : ℍ[FiniteAdeleRing (𝓞 F) F,algebraMap F _ (a : F),algebraMap F _ (b : F)]ˣ}
    (hx : normForm _ 0 _ x.val = 1) :
    ∃ y : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ,
      Units.map (finitePart a b : _ →* _) y = x ∧ normForm _ 0 _ y.val = 1 := by
  -- The adele ring is by definition the product of the infinite and the finite adele rings.
  let σ : ℍ[FiniteAdeleRing (𝓞 F) F,algebraMap F _ (a : F),algebraMap F _ (b : F)] →*
      ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b] :=
    extendByOne _ 0 _ (RingHom.snd (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))
      (AddMonoidHom.inr _ _) (fun _ _ ↦ Prod.ext (mul_zero _).symm rfl) (fun _ ↦ rfl)
      (AdeleRing.algebraMap_snd_def ..) (map_zero _) (AdeleRing.algebraMap_snd_def ..)
  refine ⟨Units.map σ x, ?_, (normForm_extendByOne ..).trans ?_⟩
  · ext1
    exact map_extendByOne ..
  · rw [hx, add_sub_cancel]

/-- The component at `v` has the coordinates of the component at `v` of the finite part, a
quaternion over a restricted product. -/
theorem equivTuple_evalRestrictedProduct_finitePart (v : HeightOneSpectrum (𝓞 F))
    (x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]) (k : Fin 4) :
    equivTuple _ _ _ (evalRestrictedProduct v (finitePart a b x)) k =
      equivTuple _ _ _ (evalFinitePlace a b v x) k := by
  -- The finite adele ring is by definition a restricted product.
  exact (equivTuple_evalRestrictedProduct v (finitePart a b x) k).trans <|
    (congrArg (fun t : FiniteAdeleRing (𝓞 F) F ↦ t v) (equivTuple_finitePart x k)).trans
      (equivTuple_evalFinitePlace v x k).symm

/-- An adelic quaternion is determined by its components. -/
theorem ext_evalPlace {x y : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]}
    (hinf : ∀ w, evalInfinitePlace a b w x = evalInfinitePlace a b w y)
    (hfin : ∀ v, evalFinitePlace a b v x = evalFinitePlace a b v y) : x = y := by
  have h : finitePart a b x = finitePart a b y := ext_evalRestrictedProduct fun v ↦
    (equivTuple _ _ _).injective <| funext fun k ↦ by
      rw [equivTuple_evalRestrictedProduct_finitePart, hfin,
        equivTuple_evalRestrictedProduct_finitePart]
  refine (equivTuple _ _ _).injective (funext fun k ↦ AdeleRing.ext (fun w ↦ ?_) fun v ↦ ?_)
  · rw [← equivTuple_evalInfinitePlace, hinf, equivTuple_evalInfinitePlace]
  · rw [← equivTuple_finitePart, h, equivTuple_finitePart]

/-- An adelic quaternion has integral coordinates at almost all finite places. -/
theorem eventually_forall_equivTuple_evalFinitePlace_mem
    (y : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]) :
    ∀ᶠ v in cofinite, ∀ k, equivTuple _ _ _ (evalFinitePlace a b v y) k ∈
      v.adicCompletionIntegers F := by
  simpa only [equivTuple_evalRestrictedProduct_finitePart] using
    eventually_forall_equivTuple_evalRestrictedProduct_mem (finitePart a b y)

/-- A family of local quaternions, almost all with integral coordinates, comes from an adelic
quaternion. -/
theorem exists_evalPlace_eq
    (x : ∀ w : InfinitePlace F, ℍ[w.Completion,algebraMap F _ (a : F),algebraMap F _ (b : F)])
    (y : ∀ v : HeightOneSpectrum (𝓞 F),
      ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)])
    (hy : ∀ᶠ v in cofinite, ∀ k, equivTuple _ _ _ (y v) k ∈ v.adicCompletionIntegers F) :
    ∃ z : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b],
      (∀ w, evalInfinitePlace a b w z = x w) ∧ ∀ v, evalFinitePlace a b v z = y v := by
  obtain ⟨f, hf⟩ := exists_forall_evalRestrictedProduct_eq
    (a := algebraMap F (FiniteAdeleRing (𝓞 F) F) a) (b := 0)
    (c := algebraMap F (FiniteAdeleRing (𝓞 F) F) b)
    (fun v ↦ (equivTuple _ _ _).symm (equivTuple _ _ _ (y v)))
    (by simpa only [Equiv.apply_symm_apply] using hy)
  refine ⟨(equivTuple _ _ _).symm fun k ↦ (fun w ↦ equivTuple _ _ _ (x w) k, equivTuple _ _ _ f k),
    fun w ↦ (equivTuple _ _ _).injective (funext fun k ↦ ?_),
    fun v ↦ (equivTuple _ _ _).injective (funext fun k ↦ ?_)⟩
  · rw [equivTuple_evalInfinitePlace, Equiv.apply_symm_apply]
  · rw [equivTuple_evalFinitePlace, Equiv.apply_symm_apply]
    -- The finite adele ring is by definition a restricted product.
    exact (equivTuple_evalRestrictedProduct v f k).symm.trans (by rw [hf, Equiv.apply_symm_apply])

/-- A family of units of the local quaternion algebras, almost all with integral coordinates
together with their inverses, comes from an adelic unit. -/
theorem exists_units_evalPlace_eq
    (x : ∀ w : InfinitePlace F, ℍ[w.Completion,algebraMap F _ (a : F),algebraMap F _ (b : F)]ˣ)
    (y : ∀ v : HeightOneSpectrum (𝓞 F),
      ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)]ˣ)
    (hy : ∀ᶠ v in cofinite, ∀ k, equivTuple _ _ _ (y v).val k ∈ v.adicCompletionIntegers F)
    (hy' : ∀ᶠ v in cofinite, ∀ k, equivTuple _ _ _ (y v)⁻¹.val k ∈ v.adicCompletionIntegers F) :
    ∃ z : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ,
      (∀ w, Units.map (evalInfinitePlace a b w : _ →* _) z = x w) ∧
        ∀ v, Units.map (evalFinitePlace a b v : _ →* _) z = y v := by
  obtain ⟨z, hz, hz'⟩ := exists_evalPlace_eq (fun w ↦ (x w).val) (fun v ↦ (y v).val) hy
  obtain ⟨t, ht, ht'⟩ := exists_evalPlace_eq (fun w ↦ (x w)⁻¹.val) (fun v ↦ (y v)⁻¹.val) hy'
  exact ⟨⟨z, t, ext_evalPlace (by simp [hz, ht]) (by simp [hz', ht']),
    ext_evalPlace (by simp [hz, ht]) (by simp [hz', ht'])⟩,
    fun w ↦ by ext1; simp [hz], fun v ↦ by ext1; simp [hz']⟩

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

/-- The embedding at a finite place is injective. -/
theorem finitePlaceEmbedding_injective (v : HeightOneSpectrum (𝓞 F)) :
    Function.Injective (finitePlaceEmbedding a b v) :=
  extendByOne_injective ..

/-- The component at `w` of the embedding at `w`. -/
@[simp]
theorem evalInfinitePlace_infinitePlaceEmbedding (w : InfinitePlace F)
    (x : ℍ[w.Completion,algebraMap F _ (a : F),algebraMap F _ (b : F)]) :
    evalInfinitePlace a b w (infinitePlaceEmbedding a b w x) = x :=
  map_extendByOne ..

/-- The embedding at an infinite place is injective. -/
theorem infinitePlaceEmbedding_injective (w : InfinitePlace F) :
    Function.Injective (infinitePlaceEmbedding a b w) :=
  extendByOne_injective ..

/-- The embedding at a finite place is `1` at the infinite places. -/
@[simp]
theorem evalInfinitePlace_finitePlaceEmbedding (w : InfinitePlace F) (v : HeightOneSpectrum (𝓞 F))
    (x : ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)]) :
    evalInfinitePlace a b w (finitePlaceEmbedding a b v x) = 1 :=
  map_extendByOne_eq_one _ _ _ _ _ _ (fun y ↦ by simp) _ _ _ _

/-- The embedding at a finite place is `1` at the other finite places. -/
@[simp]
theorem evalFinitePlace_finitePlaceEmbedding_of_ne {u v : HeightOneSpectrum (𝓞 F)} (h : u ≠ v)
    (x : ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)]) :
    evalFinitePlace a b u (finitePlaceEmbedding a b v x) = 1 :=
  map_extendByOne_eq_one _ _ _ _ _ _
    (fun y ↦ by simp [FiniteAdeleRing.single_apply_of_ne h]) _ _ _ _

/-- The embedding at an infinite place is `1` at the finite places. -/
@[simp]
theorem evalFinitePlace_infinitePlaceEmbedding (v : HeightOneSpectrum (𝓞 F)) (w : InfinitePlace F)
    (x : ℍ[w.Completion,algebraMap F _ (a : F),algebraMap F _ (b : F)]) :
    evalFinitePlace a b v (infinitePlaceEmbedding a b w x) = 1 :=
  map_extendByOne_eq_one _ _ _ _ _ _ (fun y ↦ by classical simp) _ _ _ _

/-- The embedding at an infinite place is `1` at the other infinite places. -/
@[simp]
theorem evalInfinitePlace_infinitePlaceEmbedding_of_ne {u w : InfinitePlace F} (h : u ≠ w)
    (x : ℍ[w.Completion,algebraMap F _ (a : F),algebraMap F _ (b : F)]) :
    evalInfinitePlace a b u (infinitePlaceEmbedding a b w x) = 1 :=
  map_extendByOne_eq_one _ _ _ _ _ _ (fun y ↦ by classical simp [h]) _ _ _ _

/-- The embedding at an infinite place has finite part `1`. -/
@[simp]
theorem finitePart_infinitePlaceEmbedding (w : InfinitePlace F)
    (x : ℍ[w.Completion,algebraMap F _ (a : F),algebraMap F _ (b : F)]) :
    finitePart a b (infinitePlaceEmbedding a b w x) = 1 :=
  map_extendByOne_eq_one _ _ _ _ _ _
    (fun y ↦ by classical
      rw [AddMonoidHom.coe_ofClass, AdeleRing.infiniteSingle_apply, RingHom.coe_snd]) _ _ _ _

/-- Embedding the component at `v` of `x` gives the cut of `x` along the idempotent at `v`. -/
@[simp]
theorem finitePlaceEmbedding_evalFinitePlace (v : HeightOneSpectrum (𝓞 F))
    (x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]) :
    finitePlaceEmbedding a b v (evalFinitePlace a b v x) =
      ((AdeleRing.orthogonalIdempotents_placeIdempotent F).idem (.inr v)).cut x := by
  refine (extendByOne_map ..).trans ?_
  simp only [IsIdempotentElem.cut_apply, AddMonoidHom.coe_ofClass, AdeleRing.single_one]

/-- Embedding the component at `w` of `x` gives the cut of `x` along the idempotent at `w`. -/
@[simp]
theorem infinitePlaceEmbedding_evalInfinitePlace (w : InfinitePlace F)
    (x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]) :
    infinitePlaceEmbedding a b w (evalInfinitePlace a b w x) =
      ((AdeleRing.orthogonalIdempotents_placeIdempotent F).idem (.inl w)).cut x := by
  refine (extendByOne_map ..).trans ?_
  simp only [IsIdempotentElem.cut_apply, AddMonoidHom.coe_ofClass, AdeleRing.infiniteSingle_one]

/-- The component at `w` of a rational quaternion. -/
@[simp]
theorem evalInfinitePlace_map (w : InfinitePlace F) (y : ℍ[F,(a : F),(b : F)]) :
    evalInfinitePlace a b w (map (a : F) 0 (b : F) (algebraMap F 𝔸[F]) rfl (map_zero _) rfl y) =
      map (a : F) 0 (b : F) (algebraMap F w.Completion) rfl (map_zero _) rfl y := by
  rw [evalInfinitePlace, ← RingHom.comp_apply, map_comp]
  simp only [AlgHom.comp_algebraMap]

/-- The component at `v` of a rational quaternion. -/
@[simp]
theorem evalFinitePlace_map (v : HeightOneSpectrum (𝓞 F)) (y : ℍ[F,(a : F),(b : F)]) :
    evalFinitePlace a b v (map (a : F) 0 (b : F) (algebraMap F 𝔸[F]) rfl (map_zero _) rfl y) =
      map (a : F) 0 (b : F) (algebraMap F (v.adicCompletion F)) rfl (map_zero _) rfl y := by
  rw [evalFinitePlace, ← RingHom.comp_apply, map_comp]
  simp only [AlgHom.comp_algebraMap]

/-- The finite part of a rational quaternion. -/
@[simp]
theorem finitePart_map (y : ℍ[F,(a : F),(b : F)]) :
    finitePart a b (map (a : F) 0 (b : F) (algebraMap F 𝔸[F]) rfl (map_zero _) rfl y) =
      map (a : F) 0 (b : F) (algebraMap F (FiniteAdeleRing (𝓞 F) F)) rfl (map_zero _) rfl y := by
  refine (equivTuple _ _ _).injective (funext fun k ↦ ?_)
  rw [equivTuple_finitePart, equivTuple_map, equivTuple_map, AdeleRing.algebraMap_snd_def]

/-- The component at `v` of the finite part of `x` is the component of `x`. -/
@[simp]
theorem map_proj_finitePart (v : HeightOneSpectrum (𝓞 F))
    (x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]) :
    map _ 0 _ (FiniteAdeleRing.proj F v : FiniteAdeleRing (𝓞 F) F →+* v.adicCompletion F)
      (by rw [RingHom.coe_coe, AlgHomClass.commutes]) (map_zero _)
      (by rw [RingHom.coe_coe, AlgHomClass.commutes]) (finitePart a b x) =
        evalFinitePlace a b v x := by
  refine (equivTuple _ _ _).injective (funext fun k ↦ ?_)
  rw [equivTuple_map, equivTuple_finitePart, equivTuple_evalFinitePlace]
  simp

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

/-! ### Units

The following are the statements above for the induced homomorphisms of unit groups. -/

/-- The quaternion underlying the component at `w` of a unit. -/
theorem coe_unitsMap_evalInfinitePlace (w : InfinitePlace F)
    (x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ) :
    (Units.map (evalInfinitePlace a b w : _ →* _) x).val = evalInfinitePlace a b w x := by
  simp

/-- The quaternion underlying the component at `v` of a unit. -/
theorem coe_unitsMap_evalFinitePlace (v : HeightOneSpectrum (𝓞 F))
    (x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ) :
    (Units.map (evalFinitePlace a b v : _ →* _) x).val = evalFinitePlace a b v x := by
  simp

/-- The quaternion underlying the finite part of a unit. -/
theorem coe_unitsMap_finitePart (x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ) :
    (Units.map (finitePart a b : _ →* _) x).val = finitePart a b x := by
  simp

/-- The component at `v` of the embedding of a unit at `v`. -/
@[simp]
theorem unitsMap_evalFinitePlace_finitePlaceEmbedding (v : HeightOneSpectrum (𝓞 F))
    (d : ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)]ˣ) :
    Units.map (evalFinitePlace a b v : _ →* _) (Units.map (finitePlaceEmbedding a b v) d) =
      d := by
  ext1
  simp

/-- The component at `w` of the embedding of a unit at `w`. -/
@[simp]
theorem unitsMap_evalInfinitePlace_infinitePlaceEmbedding (w : InfinitePlace F)
    (d : ℍ[w.Completion,algebraMap F _ (a : F),algebraMap F _ (b : F)]ˣ) :
    Units.map (evalInfinitePlace a b w : _ →* _) (Units.map (infinitePlaceEmbedding a b w) d) =
      d := by
  ext1
  simp

/-- The embedding of a unit at a finite place is `1` at the infinite places. -/
@[simp]
theorem unitsMap_evalInfinitePlace_finitePlaceEmbedding (w : InfinitePlace F)
    (v : HeightOneSpectrum (𝓞 F))
    (d : ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)]ˣ) :
    Units.map (evalInfinitePlace a b w : _ →*
      ℍ[w.Completion,algebraMap F _ (a : F),algebraMap F _ (b : F)])
        (Units.map (finitePlaceEmbedding a b v) d) = 1 := by
  ext1
  simp

/-- The embedding of a unit at a finite place is `1` at the other finite places. -/
@[simp]
theorem unitsMap_evalFinitePlace_finitePlaceEmbedding_of_ne {u v : HeightOneSpectrum (𝓞 F)}
    (h : u ≠ v) (d : ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)]ˣ) :
    Units.map (evalFinitePlace a b u : _ →*
      ℍ[u.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)])
        (Units.map (finitePlaceEmbedding a b v) d) = 1 := by
  ext1
  simp [h]

/-- The embedding of a unit at an infinite place is `1` at the finite places. -/
@[simp]
theorem unitsMap_evalFinitePlace_infinitePlaceEmbedding (v : HeightOneSpectrum (𝓞 F))
    (w : InfinitePlace F) (d : ℍ[w.Completion,algebraMap F _ (a : F),algebraMap F _ (b : F)]ˣ) :
    Units.map (evalFinitePlace a b v : _ →*
      ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)])
        (Units.map (infinitePlaceEmbedding a b w) d) = 1 := by
  ext1
  simp

/-- The embedding of a unit at an infinite place is `1` at the other infinite places. -/
@[simp]
theorem unitsMap_evalInfinitePlace_infinitePlaceEmbedding_of_ne {u w : InfinitePlace F}
    (h : u ≠ w) (d : ℍ[w.Completion,algebraMap F _ (a : F),algebraMap F _ (b : F)]ˣ) :
    Units.map (evalInfinitePlace a b u : _ →*
      ℍ[u.Completion,algebraMap F _ (a : F),algebraMap F _ (b : F)])
        (Units.map (infinitePlaceEmbedding a b w) d) = 1 := by
  ext1
  simp [h]

/-- The component at `w` of a rational unit, as a unit. -/
@[simp]
theorem unitsMap_evalInfinitePlace_adelicUnitEmbedding (w : InfinitePlace F)
    (y : ℍ[F,(a : F),(b : F)]ˣ) :
    Units.map (evalInfinitePlace a b w : _ →* _) (adelicUnitEmbedding a b y) =
      Units.map (map (a : F) 0 (b : F) (algebraMap F w.Completion) rfl (map_zero _)
        rfl).toMonoidHom y := by
  ext1
  simp

/-- The component at `v` of a rational unit, as a unit. -/
@[simp]
theorem unitsMap_evalFinitePlace_adelicUnitEmbedding (v : HeightOneSpectrum (𝓞 F))
    (y : ℍ[F,(a : F),(b : F)]ˣ) :
    Units.map (evalFinitePlace a b v : _ →* _) (adelicUnitEmbedding a b y) =
      Units.map (map (a : F) 0 (b : F) (algebraMap F (v.adicCompletion F)) rfl (map_zero _)
        rfl).toMonoidHom y := by
  ext1
  simp

/-- The finite part of a rational unit, as a unit. -/
@[simp]
theorem unitsMap_finitePart_adelicUnitEmbedding (y : ℍ[F,(a : F),(b : F)]ˣ) :
    Units.map (finitePart a b : _ →* _) (adelicUnitEmbedding a b y) =
      Units.map (map (a : F) 0 (b : F) (algebraMap F (FiniteAdeleRing (𝓞 F) F)) rfl (map_zero _)
        rfl).toMonoidHom y := by
  ext1
  simp

/-- The embedding of a unit at an infinite place has finite part `1`. -/
@[simp]
theorem unitsMap_finitePart_infinitePlaceEmbedding (w : InfinitePlace F)
    (d : ℍ[w.Completion,algebraMap F _ (a : F),algebraMap F _ (b : F)]ˣ) :
    Units.map (finitePart a b : _ →*
      ℍ[FiniteAdeleRing (𝓞 F) F,algebraMap F _ (a : F),algebraMap F _ (b : F)])
        (Units.map (infinitePlaceEmbedding a b w) d) = 1 := by
  ext1
  simp

/-- The component at `v` of the finite part of a unit is the component of the unit. -/
@[simp]
theorem unitsMap_map_proj_finitePart (v : HeightOneSpectrum (𝓞 F))
    (x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ) :
    Units.map (map _ 0 _ (FiniteAdeleRing.proj F v : FiniteAdeleRing (𝓞 F) F →+* v.adicCompletion F)
      (by rw [RingHom.coe_coe, AlgHomClass.commutes]) (map_zero _)
      (by rw [RingHom.coe_coe, AlgHomClass.commutes])).toMonoidHom
        (Units.map (finitePart a b : _ →*
          ℍ[FiniteAdeleRing (𝓞 F) F,algebraMap F _ (a : F),algebraMap F _ (b : F)]) x) =
      Units.map (evalFinitePlace a b v : _ →*
        ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)]) x := by
  ext1
  simp

/-- Embedding the component at `v` of a unit gives its cut along the idempotent at `v`. -/
theorem unitsMap_finitePlaceEmbedding_evalFinitePlace (v : HeightOneSpectrum (𝓞 F))
    (x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ) :
    Units.map (finitePlaceEmbedding a b v) (Units.map (evalFinitePlace a b v : _ →* _) x) =
      Units.map ((AdeleRing.orthogonalIdempotents_placeIdempotent F).idem (.inr v)).cut x := by
  ext1
  rw [Units.coe_map, coe_unitsMap_evalFinitePlace, finitePlaceEmbedding_evalFinitePlace,
    Units.coe_map]

/-- Embedding the component at `w` of a unit gives its cut along the idempotent at `w`. -/
theorem unitsMap_infinitePlaceEmbedding_evalInfinitePlace (w : InfinitePlace F)
    (x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ) :
    Units.map (infinitePlaceEmbedding a b w) (Units.map (evalInfinitePlace a b w : _ →* _) x) =
      Units.map ((AdeleRing.orthogonalIdempotents_placeIdempotent F).idem (.inl w)).cut x := by
  ext1
  rw [Units.coe_map, coe_unitsMap_evalInfinitePlace, infinitePlaceEmbedding_evalInfinitePlace,
    Units.coe_map]

/-! ### Reduced norm and conjugation -/

/-- An adelic quaternion has reduced norm `1` exactly when all its components do. -/
theorem normForm_eq_one_iff_forall_evalPlace
    {x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]} :
    normForm _ 0 _ x = 1 ↔ (∀ w, normForm _ 0 _ (evalInfinitePlace a b w x) = 1) ∧
      ∀ v, normForm _ 0 _ (evalFinitePlace a b v x) = 1 := by
  simp only [normForm_evalInfinitePlace, normForm_evalFinitePlace]
  exact ⟨fun h ↦ by simp [h], fun h ↦ AdeleRing.ext (by simpa using h.1) (by simpa using h.2)⟩

/-- Conjugating the embedding at a finite place by an adelic unit conjugates by its component. -/
theorem mul_unitsMap_finitePlaceEmbedding_mul_inv (v : HeightOneSpectrum (𝓞 F))
    (g : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ)
    (d : ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)]ˣ) :
    g * Units.map (finitePlaceEmbedding a b v) d * g⁻¹ =
      Units.map (finitePlaceEmbedding a b v) (Units.map (evalFinitePlace a b v : _ →* _) g * d *
        (Units.map (evalFinitePlace a b v : _ →* _) g)⁻¹) :=
  mul_unitsMap_extendByOne_mul_inv ..

/-- Conjugating the embedding at an infinite place by an adelic unit conjugates by its component. -/
theorem mul_unitsMap_infinitePlaceEmbedding_mul_inv (w : InfinitePlace F)
    (g : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ)
    (d : ℍ[w.Completion,algebraMap F _ (a : F),algebraMap F _ (b : F)]ˣ) :
    g * Units.map (infinitePlaceEmbedding a b w) d * g⁻¹ =
      Units.map (infinitePlaceEmbedding a b w) (Units.map (evalInfinitePlace a b w : _ →* _) g *
        d * (Units.map (evalInfinitePlace a b w : _ →* _) g)⁻¹) :=
  mul_unitsMap_extendByOne_mul_inv ..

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

/-- The reduced norm of the embedding at a finite place `v` is the adele with component the reduced
norm at `v` and `1` at every other place. -/
@[simp]
theorem normForm_finitePlaceEmbedding (v : HeightOneSpectrum (𝓞 F))
    (x : ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)]) :
    normForm _ 0 _ (finitePlaceEmbedding a b v x) =
      AdeleRing.single F v (normForm _ 0 _ x) + (1 - AdeleRing.single F v 1) :=
  normForm_extendByOne ..

/-- The reduced norm of the embedding at an infinite place `w` is the adele with component the
reduced norm at `w` and `1` at every other place. -/
@[simp]
theorem normForm_infinitePlaceEmbedding (w : InfinitePlace F)
    (x : ℍ[w.Completion,algebraMap F _ (a : F),algebraMap F _ (b : F)]) :
    normForm _ 0 _ (infinitePlaceEmbedding a b w x) =
      AdeleRing.infiniteSingle F w (normForm _ 0 _ x) + (1 - AdeleRing.infiniteSingle F w 1) :=
  normForm_extendByOne ..

/-- The reduced trace of the embedding at a finite place `v` is the adele with component the reduced
trace at `v` and `2` at every other place. -/
@[simp]
theorem reducedTrace_finitePlaceEmbedding (v : HeightOneSpectrum (𝓞 F))
    (x : ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)]) :
    reducedTrace _ 0 _ (finitePlaceEmbedding a b v x) =
      AdeleRing.single F v (reducedTrace _ 0 _ x) + 2 * (1 - AdeleRing.single F v 1) :=
  reducedTrace_extendByOne ..

/-- The reduced trace of the embedding at an infinite place `w` is the adele with component the
reduced trace at `w` and `2` at every other place. -/
@[simp]
theorem reducedTrace_infinitePlaceEmbedding (w : InfinitePlace F)
    (x : ℍ[w.Completion,algebraMap F _ (a : F),algebraMap F _ (b : F)]) :
    reducedTrace _ 0 _ (infinitePlaceEmbedding a b w x) =
      AdeleRing.infiniteSingle F w (reducedTrace _ 0 _ x) +
        2 * (1 - AdeleRing.infiniteSingle F w 1) :=
  reducedTrace_extendByOne ..

/-- The embedding at a finite place preserves reduced norm `1`. -/
theorem normForm_finitePlaceEmbedding_eq_one {v : HeightOneSpectrum (𝓞 F)}
    {x : ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)]}
    (hx : normForm _ 0 _ x = 1) : normForm _ 0 _ (finitePlaceEmbedding a b v x) = 1 := by
  rw [normForm_finitePlaceEmbedding, hx, add_sub_cancel]

/-- The embedding at an infinite place preserves reduced norm `1`. -/
theorem normForm_infinitePlaceEmbedding_eq_one {w : InfinitePlace F}
    {x : ℍ[w.Completion,algebraMap F _ (a : F),algebraMap F _ (b : F)]}
    (hx : normForm _ 0 _ x = 1) : normForm _ 0 _ (infinitePlaceEmbedding a b w x) = 1 := by
  rw [normForm_infinitePlaceEmbedding, hx, add_sub_cancel]

variable [TopologicalSpace ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]]
  [IsModuleTopology 𝔸[F] ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]]

/-- If a closed subgroup contains the local points of reduced norm `1` at every place, then it
contains every adelic unit of reduced norm `1`. -/
theorem ker_units_map_normFormMonoidHom_le_of_forall_place
    {H : Subgroup ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ}
    (hH : IsClosed (H : Set ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ))
    (hinf : ∀ w : InfinitePlace F, (Units.map (normFormMonoidHom (algebraMap F w.Completion a) 0
      (algebraMap F w.Completion b))).ker ≤ H.comap (Units.map (infinitePlaceEmbedding a b w)))
    (hfin : ∀ v : HeightOneSpectrum (𝓞 F), (Units.map (normFormMonoidHom
      (algebraMap F (v.adicCompletion F) a) 0 (algebraMap F (v.adicCompletion F) b))).ker ≤
        H.comap (Units.map (finitePlaceEmbedding a b v))) :
    (Units.map (normFormMonoidHom (algebraMap F 𝔸[F] a) 0 (algebraMap F 𝔸[F] b))).ker ≤ H := by
  intro x hx
  have hx := normForm_eq_one_iff_forall_evalPlace.1
    ((mem_ker_units_map_normFormMonoidHom_iff _ _ _).1 hx)
  refine (AdeleRing.orthogonalIdempotents_placeIdempotent F).mem_of_forall_unitsMap_cut_mem
    (AdeleRing.hasSum_placeIdempotent F) hH fun i ↦ ?_
  rcases i with w | v
  · rw [← unitsMap_infinitePlaceEmbedding_evalInfinitePlace, ← Subgroup.mem_comap]
    refine hinf w ((mem_ker_units_map_normFormMonoidHom_iff _ _ _).2 ?_)
    rw [coe_unitsMap_evalInfinitePlace, hx.1 w]
  · rw [← unitsMap_finitePlaceEmbedding_evalFinitePlace, ← Subgroup.mem_comap]
    refine hfin v ((mem_ker_units_map_normFormMonoidHom_iff _ _ _).2 ?_)
    rw [coe_unitsMap_evalFinitePlace, hx.2 v]

/-- The component at an infinite place is continuous for the module topologies. -/
@[fun_prop]
theorem continuous_evalInfinitePlace (w : InfinitePlace F)
    [TopologicalSpace ℍ[w.Completion,algebraMap F _ (a : F),algebraMap F _ (b : F)]]
    [IsModuleTopology w.Completion
      ℍ[w.Completion,algebraMap F _ (a : F),algebraMap F _ (b : F)]] :
    Continuous (evalInfinitePlace a b w) :=
  have := _root_.QuaternionAlgebra.isTopologicalRing (algebraMap F w.Completion a) 0
    (algebraMap F w.Completion b)
  continuous_map _ _ _ _ _ _ _ (AdeleRing.infiniteProj F w).continuous

/-- The component at a finite place is continuous for the module topologies. -/
@[fun_prop]
theorem continuous_evalFinitePlace (v : HeightOneSpectrum (𝓞 F))
    [TopologicalSpace ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)]]
    [IsModuleTopology (v.adicCompletion F)
      ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)]] :
    Continuous (evalFinitePlace a b v) :=
  have := _root_.QuaternionAlgebra.isTopologicalRing (algebraMap F (v.adicCompletion F) a) 0
    (algebraMap F (v.adicCompletion F) b)
  continuous_map _ _ _ _ _ _ _ (AdeleRing.proj F v).continuous

/-- The embedding at a finite place is continuous for the module topologies. -/
@[fun_prop]
theorem continuous_finitePlaceEmbedding (v : HeightOneSpectrum (𝓞 F))
    [TopologicalSpace ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)]]
    [IsModuleTopology (v.adicCompletion F)
      ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)]] :
    Continuous (finitePlaceEmbedding a b v) :=
  continuous_extendByOne _ _ _ _ _ _ _ _ (AdeleRing.single F v).continuous

/-- The embedding at an infinite place is continuous for the module topologies. -/
@[fun_prop]
theorem continuous_infinitePlaceEmbedding (w : InfinitePlace F)
    [TopologicalSpace ℍ[w.Completion,algebraMap F _ (a : F),algebraMap F _ (b : F)]]
    [IsModuleTopology w.Completion
      ℍ[w.Completion,algebraMap F _ (a : F),algebraMap F _ (b : F)]] :
    Continuous (infinitePlaceEmbedding a b w) :=
  continuous_extendByOne _ _ _ _ _ _ _ _ (AdeleRing.infiniteSingle F w).continuous

/-- Taking the finite part is continuous for the module topologies. -/
@[fun_prop]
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
