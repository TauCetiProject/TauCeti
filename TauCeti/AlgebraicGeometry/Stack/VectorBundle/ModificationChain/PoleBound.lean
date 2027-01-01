/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.Substack.SigmaOver
public import TauCeti.AlgebraicGeometry.Stack.VectorBundle.ModificationChain
public import TauCeti.AlgebraicGeometry.VectorBundle.ModificationChain.PoleBound
public import TauCeti.CategoryTheory.Sites.Descent.Core
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.FinitePresentation
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.SchematicDensity
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Sum
import TauCeti.AlgebraicGeometry.IdealSheaf.Product.Finite
import TauCeti.AlgebraicGeometry.Morphisms.QuasiCompact
import TauCeti.AlgebraicGeometry.Sites.Fpqc

/-!
# Bounded poles on the stack of chains of modifications

Let `Y` be a scheme over `S`, and let `I_j` and `J_j` be ideal sheaves on `Y`. On the stack
`modificationChainStack n U` of chains of modifications `E₀ ⤳ E₁ ⤳ ⋯ ⤳ E_k` of vector bundles of
rank `n`, consider the points over `T` for which the poles of `E_j ⤳ E_{j + 1}` are bounded by the
inverse image of `I_j` in `T ×_S Y`, and those of its inverse by the inverse image of `J_j`. If the
`I_j` and `J_j` define relative effective Cartier divisors, this condition is stable under base
change. If the modifications are defined on opens with quasi-compact inclusions which contain the
complements of such divisors, it is local for the fpqc topology. It is a closed condition if in
addition `Y ⟶ S` is quasi-compact and locally of finite presentation, and the latter divisors are
finite over `S`: for a point over an affine scheme `T`, it holds exactly over a closed subscheme of
`T`.

The case of a curve and the graphs of its legs is treated in
`TauCeti.AlgebraicGeometry.Stack.VectorBundle.GlobalHecke.PoleBound`.

## Main declarations

* `TauCeti.AlgebraicGeometry.modificationChainStack.isPoleBounded`: the points of the stack of
  chains of modifications with bounded poles;
* `TauCeti.AlgebraicGeometry.modificationChainStack.isClosedUnderMapObj_isPoleBounded`,
  `TauCeti.AlgebraicGeometry.modificationChainStack.isLocal_isPoleBounded`: base change and descent
  for the fpqc topology;
* `TauCeti.AlgebraicGeometry.modificationChainStack.isClosed_ofObjectProperty_isPoleBounded`: the
  points with bounded poles form a closed substack.
-/

public section

open CategoryTheory Limits Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open Scheme.IdealSheafData

universe u

noncomputable section

namespace modificationChainStack

variable {n : ℕ} {S : Scheme.{u}} {Y : Over S} {k : ℕ} {U : Fin k → Y.left.Opens}

variable (n U) in
/-- For ideal sheaves `I_j` and `J_j` on `Y`, the property of a point of the stack of chains of
modifications over `T` that the poles of the modification `E_j ⤳ E_{j + 1}` are bounded by the
inverse image of `I_j` in `T ×_S Y`, and those of its inverse by the inverse image of `J_j`. -/
def isPoleBounded (I J : Fin k → Y.left.IdealSheafData) :
    (modificationChainStack n U).ObjectProperty where
  prop T := fun x ↦ ModificationChain.isPoleBounded (n := n)
    (U := fun j ↦ pullback.snd T.as.unop.hom Y.hom ⁻¹ᵁ U j)
    (fun j ↦ (I j).comap (pullback.snd T.as.unop.hom Y.hom))
    (fun j ↦ (J j).comap (pullback.snd T.as.unop.hom Y.hom))
    ((modificationChainStack.objEquiv n U T.as.unop).functor.obj x).of

variable {D I J I' J' : Fin k → Y.left.IdealSheafData} {T T' : Over S}

/-- A point of the stack of chains has bounded poles if and only if its chain of modifications on
`T ×_S Y` has. -/
@[simp]
lemma isPoleBounded_prop_iff (x : (modificationChainStack n U).obj (.mk (op T))) :
    (isPoleBounded n U I J).prop _ x ↔
      ModificationChain.isPoleBounded (n := n) (U := fun j ↦ pullback.snd T.hom Y.hom ⁻¹ᵁ U j)
        (fun j ↦ (I j).comap (pullback.snd T.hom Y.hom))
        (fun j ↦ (J j).comap (pullback.snd T.hom Y.hom))
        ((modificationChainStack.objEquiv n U T).functor.obj x).of := Iff.rfl

instance : (isPoleBounded n U I J).IsClosedUnderIsomorphisms where
  isClosedUnderIsomorphisms T := ⟨fun {x y} e hx ↦ by
    let i : ((modificationChainStack.objEquiv n U T.as.unop).functor.obj x).of ≅
        ((modificationChainStack.objEquiv n U T.as.unop).functor.obj y).of :=
      ((modificationChainStack.objEquiv n U T.as.unop).functor.map e.hom).iso
    exact (isPoleBounded_prop_iff (T := T.as.unop) y).mpr
      ((ModificationChain.isPoleBounded _ _).prop_of_iso i
        ((isPoleBounded_prop_iff (T := T.as.unop) x).mp hx))⟩

/-- Bounds on the poles are weaker for smaller ideals. -/
lemma isPoleBounded_prop_anti (hI : I' ≤ I) (hJ : J' ≤ J) (T : LocallyDiscrete (Over S)ᵒᵖ) :
    (isPoleBounded n U I J).prop T ≤ (isPoleBounded n U I' J').prop T :=
  fun x hx ↦ (isPoleBounded_prop_iff (T := T.as.unop) x).mpr <|
    ModificationChain.isPoleBounded_anti
      (fun j ↦ Scheme.IdealSheafData.comap_mono _ (hI j))
      (fun j ↦ Scheme.IdealSheafData.comap_mono _ (hJ j)) _
      ((isPoleBounded_prop_iff (T := T.as.unop) x).mp hx)

/-- The base change of a point along `g : T' ⟶ T` has bounded poles if and only if the pullback of
its chain along `T' ×_S Y ⟶ T ×_S Y` has poles bounded by the inverse images of the ideals. -/
lemma isPoleBounded_prop_map_iff (g : T' ⟶ T) (x : (modificationChainStack n U).obj (.mk (op T))) :
    (isPoleBounded n U I J).prop _
        (((modificationChainStack n U).map g.op.toLoc).toFunctor.obj x) ↔
      ModificationChain.isPoleBounded
        (fun j ↦ ((I j).comap (pullback.snd T.hom Y.hom)).comap
          (((Over.fiberProduct S).obj Y).map g))
        (fun j ↦ ((J j).comap (pullback.snd T.hom Y.hom)).comap
          (((Over.fiberProduct S).obj Y).map g))
        ((ModificationChain.pullback (U := fun j ↦ pullback.snd T.hom Y.hom ⁻¹ᵁ U j)
          (W := fun j ↦ pullback.snd T'.hom Y.hom ⁻¹ᵁ U j) (((Over.fiberProduct S).obj Y).map g)
          fun j ↦ (preimage_snd_eq_preimage_fiberProduct_obj_map Y g (U j)).le).obj
            ((modificationChainStack.objEquiv n U T).functor.obj x).of) := by
  have hcomap (L : Y.left.IdealSheafData) :
      (L.comap (pullback.snd T.hom Y.hom)).comap (((Over.fiberProduct S).obj Y).map g) =
        L.comap (pullback.snd T'.hom Y.hom) := by
    -- The values of `(Over.fiberProduct S).obj Y` are the fibre products `pullback T.hom Y.hom` by
    -- definition.
    refine (L.comap_comp (((Over.fiberProduct S).obj Y).map g) _).symm.trans (congrArg L.comap ?_)
    rw [← Over.fiberProductSnd_eq, ← Over.fiberProductSnd_eq]
    exact Over.fiberProduct_obj_map_comp_fiberProductSnd Y g
  rw [isPoleBounded_prop_iff, funext fun j ↦ hcomap (I j), funext fun j ↦ hcomap (J j)]
  -- The chain on the right is the object of the composite functor in `mapObjEquivIso`, by
  -- definition of `Functor.comp`, `Functor.core` and `Core.inclusion`.
  exact (ModificationChain.isPoleBounded _ _).prop_iff_of_iso
    ((Core.inclusion _).mapIso ((modificationChainStack.mapObjEquivIso n U g).app x))

/-- Bounds given by relative effective Cartier divisors are stable under base change. -/
theorem isClosedUnderMapObj_isPoleBounded (hI : ∀ j, (I j).IsRelativeEffectiveCartier Y.hom)
    (hJ : ∀ j, (J j).IsRelativeEffectiveCartier Y.hom) :
    (isPoleBounded n U I J).IsClosedUnderMapObj where
  map_obj {T T' x} hx g := by
    have key {L : Y.left.IdealSheafData} (hL : L.IsRelativeEffectiveCartier Y.hom) :
        IsIso ((L.comap (pullback.snd T.as.unop.hom Y.hom)).pullbackSheafHom
          (((Over.fiberProduct S).obj Y).map g.as.unop)) :=
      have hL' := hL.comap_of_isPullback (IsPullback.of_hasPullback T.as.unop.hom Y.hom).flip
      Scheme.IdealSheafData.isIso_pullbackSheafHom _ _ hL'.isEffectiveCartier
        (hL'.comap_of_isPullback
          (Over.isPullback_fiberProduct_obj_map Y g.as.unop)).isEffectiveCartier
    have := fun j ↦ key (hI j)
    have := fun j ↦ key (hJ j)
    exact (isPoleBounded_prop_map_iff g.as.unop x).mpr
      (ModificationChain.isPoleBounded.pullback
        ((isPoleBounded_prop_iff (T := T.as.unop) x).mp hx) _ _)

/-- **Bounds on poles are local for the fpqc topology**, if the inclusions of the opens `U_j` are
quasi-compact, and each `U_j` contains the complement of a relative effective Cartier divisor `D_j`
over `S`. The ideals `I_j` and `J_j` are arbitrary. -/
theorem isLocal_isPoleBounded [∀ j, QuasiCompact (U j).ι]
    (hD : ∀ j, (D j).IsRelativeEffectiveCartier Y.hom) (hU : ∀ j, (D j).support.compl ≤ U j) :
    (isPoleBounded n U I J).IsLocal (Scheme.fpqcTopology.over S) where
  prop_of_covering {T x R} hR h := by
    have := fun j ↦ (hD j).isSchemeTheoreticallyDominant_preimage_ι
      (IsPullback.of_hasPullback T.hom Y.hom).flip (hU j)
    -- Every point `z` of `T ×_S Y` lies in the image of the base change of a flat arrow of `R`.
    choose Z g₀ hflat hg₀ y hy using fun z : ↥(pullback T.hom Y.hom) ↦
      Scheme.exists_flat_mem_range_of_mem_fpqcTopology
        ((GrothendieckTopology.mem_over_iff _ _).mp hR) (pullback.fst T.hom Y.hom z)
    let g (z) : Over.mk (g₀ z ≫ T.hom) ⟶ T := Over.homMk (g₀ z)
    have hg (z) : R (g z) := (Sieve.overEquiv_iff _ _).mp (hg₀ z)
    have sq (z) := Over.isPullback_fiberProduct_obj_map Y (g z)
    have hz (z) : z ∈ Set.range (((Over.fiberProduct S).obj Y).map (g z)) :=
      have ⟨w, hw, _⟩ := Scheme.exists_preimage_of_isPullback (sq z) z (y z) (hy z).symm
      ⟨w, hw⟩
    -- The values of `Over.fiberProduct S` are the fibre products `pullback T.hom Y.hom` by
    -- definition.
    have hflat' (z) : Flat (X := pullback (g₀ z ≫ T.hom) Y.hom) (Y := pullback T.hom Y.hom)
      (((Over.fiberProduct S).obj Y).map (g z)) :=
        MorphismProperty.of_isPullback (sq z).flip (hflat z)
    rw [isPoleBounded_prop_iff]
    refine (ModificationChain.isPoleBounded_iff_of_flat
      (U := fun j ↦ pullback.snd T.hom Y.hom ⁻¹ᵁ U j)
      (X' := fun z ↦ pullback (g₀ z ≫ T.hom) Y.hom)
      (W := fun z j ↦ pullback.snd (g₀ z ≫ T.hom) Y.hom ⁻¹ᵁ U j)
      (g := fun z ↦ ((Over.fiberProduct S).obj Y).map (g z)) (fun z ↦ ⟨z, hz z⟩) fun z j ↦
        preimage_snd_eq_preimage_fiberProduct_obj_map Y (g z) (U j)).mpr fun z ↦ ?_
    -- As for `hflat'`, the source of `((Over.fiberProduct S).obj Y).map (g z)` is `X' z`.
    exact (isPoleBounded_prop_map_iff (g z) x).mp (h (g z) (hg z))

/-- **Bounds on poles are closed conditions.** Let `Y` be quasi-compact and locally of finite
presentation over `S`. Suppose that the inclusions of the opens `U_j` are quasi-compact, and that
each `U_j` contains the complement of a relative effective Cartier divisor `D_j` which is finite
over `S`. If the bounds given by the `I_j` and `J_j` are stable under base change and local for the
fppf topology, for instance by `isClosedUnderMapObj_isPoleBounded` and `isLocal_isPoleBounded`, then
the bounded points form a closed substack of the stack of chains of modifications. -/
theorem isClosed_ofObjectProperty_isPoleBounded [QuasiCompact Y.hom]
    [LocallyOfFinitePresentation Y.hom] [∀ j, QuasiCompact (U j).ι]
    [hDfin : ∀ j, IsFinite ((D j).subschemeι ≫ Y.hom)]
    (hD : ∀ j, (D j).IsRelativeEffectiveCartier Y.hom) (hU : ∀ j, (D j).support.compl ≤ U j)
    [(isPoleBounded n U I J).IsClosedUnderMapObj]
    [(isPoleBounded n U I J).IsLocal (Scheme.fppfTopology.over S)] :
    (Substack.ofObjectProperty (isPoleBounded n U I J)).IsClosed := by
  refine (Substack.isClosed_ofObjectProperty_iff _).mpr fun T _ x ↦ ?_
  let C := ((modificationChainStack.objEquiv n U T).functor.obj x).of
  let D' (j : Fin k) := (D j).comap (pullback.snd T.hom Y.hom)
  have sq := (IsPullback.of_hasPullback T.hom Y.hom).flip
  have hD' (j : Fin k) : (D' j).IsRelativeEffectiveCartier (pullback.fst T.hom Y.hom) :=
    (hD j).comap_of_isPullback sq
  have : CompactSpace ↥(pullback T.hom Y.hom) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.fst T.hom Y.hom)
  have := fun j ↦ (hD j).isSchemeTheoreticallyDominant_preimage_ι sq (hU j)
  obtain ⟨m, hm⟩ := (C.eventually_isPoleBounded_pow (I := D')
    (fun j ↦ (hD' j).isEffectiveCartier.fg_ideal)
    fun j ↦ ((D j).compl_support_comap _).le.trans (Scheme.Hom.preimage_mono _ (hU j))).exists
  have hpow (j : Fin k) := isRelativeEffectiveCartier_pow (hD' j) m
  have hfp (j : Fin k) : LocallyOfFinitePresentation
      ((D' j ^ m).subschemeι ≫ pullback.fst T.hom Y.hom) :=
    locallyOfFinitePresentation_subschemeι_comp_of_isEffectiveCartier (hpow j).isEffectiveCartier
  have hfin (j : Fin k) : IsFinite ((D' j ^ m).subschemeι ≫ pullback.fst T.hom Y.hom) :=
    isFinite_pow_subschemeι_comp m ((D j).isFinite_comap_subschemeι_comp_of_isPullback sq)
  obtain ⟨K, hK⟩ := ModificationChain.exists_forall_isPoleBounded_pullback_iff
    (I := fun j ↦ (I j).comap (pullback.snd T.hom Y.hom))
    (J := fun j ↦ (J j).comap (pullback.snd T.hom Y.hom)) hpow hpow
    (ModificationChain.isPoleBounded_anti (fun _ ↦ mul_le_of_le_one_left bot_le le_top)
      (fun _ ↦ mul_le_of_le_one_left bot_le le_top) _ hm)
  refine ⟨K, fun T' r ↦ (isPoleBounded_prop_map_iff r x).trans ?_⟩
  have := fun j ↦ (hD j).isSchemeTheoreticallyDominant_preimage_ι
    (IsPullback.of_hasPullback T'.hom Y.hom).flip (hU j)
  -- The source of `((Over.fiberProduct S).obj Y).map r` is `pullback T'.hom Y.hom` by definition.
  exact hK (X' := pullback T'.hom Y.hom) (Over.isPullback_fiberProduct_obj_map Y r)
    (W := fun j ↦ pullback.snd T'.hom Y.hom ⁻¹ᵁ U j) _

end modificationChainStack

end

end TauCeti.AlgebraicGeometry
