/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.BeilinsonDrinfeld.PoleBound
public import TauCeti.AlgebraicGeometry.Stack.Substack.SigmaOver
public import TauCeti.AlgebraicGeometry.Stack.VectorBundle.GlobalHecke
public import TauCeti.CategoryTheory.Sites.Descent.Core
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.FinitePresentation
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.SchematicDensity
import TauCeti.AlgebraicGeometry.IdealSheaf.Product.Finite
import TauCeti.AlgebraicGeometry.Sites.Fpqc

/-!
# Bounded Hecke stacks of the general linear group

Let `Y` be a scheme over `S`, and let `I_j` and `J_j` be ideal sheaves on `Y`. On the stack
`modificationChainStack n U` of chains of modifications `E₀ ⤳ E₁ ⤳ ⋯ ⤳ E_k` of vector bundles of
rank `n`, consider the points over `T` for which the poles of `E_j ⤳ E_{j + 1}` are bounded by the
inverse image of `I_j` in `T ×_S Y`, and those of its inverse by the inverse image of `J_j`. If the
`I_j` and `J_j` define relative effective Cartier divisors, this condition is stable under base
change, and if the modifications are defined on complements of such divisors, it is local for the
fppf topology. It is a closed condition if in addition `Y ⟶ S` is quasi-compact and locally of
finite presentation, and the divisors are finite over `S`: for a point over an affine scheme `T`, it
holds exactly over a closed subscheme of `T`.

For a smooth curve `X` over `B` and legs `(x_i)_{i ∈ I}` over `S`, we obtain closed substacks
`heckeStack.boundedSubstack p n x a b` of the Hecke stack, in which the poles are bounded by the
multiples `∑ a_i Γ_{x_i}` and `∑ b_i Γ_{x_i}` of the graphs of the legs. The case of the
tautological legs gives the bounded parts of the global Hecke stack `globalHecke f p n` over `X^I`.

These bounds are pole orders along the legs. They are coarser than bounds by dominant coweights, and
no algebraicity is claimed.

## Main declarations

* `TauCeti.AlgebraicGeometry.modificationChainStack.isPoleBounded`: the points of the stack of
  chains of modifications with bounded poles;
* `TauCeti.AlgebraicGeometry.modificationChainStack.isClosedUnderMapObj_isPoleBounded`,
  `TauCeti.AlgebraicGeometry.modificationChainStack.isLocal_isPoleBounded`: base change and descent
  for the fppf topology;
* `TauCeti.AlgebraicGeometry.modificationChainStack.isClosed_ofObjectProperty_isPoleBounded`: the
  points with bounded poles form a closed substack;
* `TauCeti.AlgebraicGeometry.heckeStack.isPoleBounded_prop_iff`: the points of the Hecke stack with
  bounded poles, as chains of modifications along the graphs of the legs;
* `TauCeti.AlgebraicGeometry.heckeStack.boundedSubstack`,
  `TauCeti.AlgebraicGeometry.heckeStack.isClosed_boundedSubstack`: the bounded Hecke stack, and that
  it is a closed substack of the Hecke stack;
* `TauCeti.AlgebraicGeometry.heckeStack.eventually_isPoleBounded_prop`: every point over a
  quasi-compact family lies in a bounded Hecke stack.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Section 1.
-/

public section

open CategoryTheory Limits Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open Scheme.IdealSheafData

universe w u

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

/-- Inverse images of ideal sheaves on `Y` in the fibre products with schemes over `S` are
compatible with base change. -/
private lemma comap_snd_comap_map (L : Y.left.IdealSheafData) (g : T' ⟶ T) :
    (L.comap (pullback.snd T.hom Y.hom)).comap (((Over.fiberProduct S).obj Y).map g) =
      L.comap (pullback.snd T'.hom Y.hom) := by
  refine (Scheme.IdealSheafData.comap_comp L (((Over.fiberProduct S).obj Y).map g) _).symm.trans
    (congrArg L.comap ?_)
  rw [← Over.fiberProductSnd_eq, ← Over.fiberProductSnd_eq]
  exact Over.fiberProduct_obj_map_comp_fiberProductSnd Y g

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
  rw [isPoleBounded_prop_iff, funext fun j ↦ comap_snd_comap_map (I j) g,
    funext fun j ↦ comap_snd_comap_map (J j) g]
  exact (ModificationChain.isPoleBounded _ _).prop_iff_of_iso
    ((Core.inclusion _).mapIso ((modificationChainStack.mapObjEquivIso n U g).app x))

/-- Relative effective Cartier divisors on `Y` over `S` stay so on `T ×_S Y` over `T`. -/
private lemma isRelativeEffectiveCartier_comap_snd {L : Y.left.IdealSheafData}
    (hL : L.IsRelativeEffectiveCartier Y.hom) (T : Over S) :
    (L.comap (pullback.snd T.hom Y.hom)).IsRelativeEffectiveCartier (pullback.fst T.hom Y.hom) :=
  hL.comap_of_isPullback (IsPullback.of_hasPullback T.hom Y.hom).flip

/-- Bounds given by relative effective Cartier divisors are stable under base change. -/
theorem isClosedUnderMapObj_isPoleBounded (hI : ∀ j, (I j).IsRelativeEffectiveCartier Y.hom)
    (hJ : ∀ j, (J j).IsRelativeEffectiveCartier Y.hom) :
    (isPoleBounded n U I J).IsClosedUnderMapObj where
  map_obj {T T' x} hx g := by
    have key {L : Y.left.IdealSheafData} (hL : L.IsRelativeEffectiveCartier Y.hom) :
        IsIso ((L.comap (pullback.snd T.as.unop.hom Y.hom)).pullbackSheafHom
          (((Over.fiberProduct S).obj Y).map g.as.unop)) :=
      Scheme.IdealSheafData.isIso_pullbackSheafHom _ _
        (isRelativeEffectiveCartier_comap_snd hL _).isEffectiveCartier
        ((comap_snd_comap_map L g.as.unop).symm ▸
          (isRelativeEffectiveCartier_comap_snd hL _).isEffectiveCartier)
    have := fun j ↦ key (hI j)
    have := fun j ↦ key (hJ j)
    exact (isPoleBounded_prop_map_iff g.as.unop x).mpr
      (ModificationChain.isPoleBounded.pullback hx _ _)

private lemma support_compl_comap_snd_le {L : Y.left.IdealSheafData} {V : Y.left.Opens}
    (hV : L.support.compl ≤ V) (T : Over S) :
    (L.comap (pullback.snd T.hom Y.hom)).support.compl ≤ pullback.snd T.hom Y.hom ⁻¹ᵁ V :=
  fun z hz ↦ hV fun h ↦ hz (by rw [Scheme.IdealSheafData.support_comap]; exact h)

/-- An open of `Y` containing the complement of a relative effective Cartier divisor has
scheme-theoretically dense inverse image in every `T ×_S Y`. -/
private lemma isSchemeTheoreticallyDominant_preimage_snd {L : Y.left.IdealSheafData}
    (hL : L.IsRelativeEffectiveCartier Y.hom) {V : Y.left.Opens} (hV : L.support.compl ≤ V)
    (T : Over S) : IsSchemeTheoreticallyDominant (pullback.snd T.hom Y.hom ⁻¹ᵁ V).ι :=
  have := (isRelativeEffectiveCartier_comap_snd hL
    T).isEffectiveCartier.isSchemeTheoreticallyDominant_support_compl_ι
  Scheme.Opens.isSchemeTheoreticallyDominant_ι_of_range_subset
    (Scheme.Opens.ι (L.comap (pullback.snd T.hom Y.hom)).support.compl)
    ((Scheme.Opens.range_ι _).trans_subset (support_compl_comap_snd_le hV T))

/-- Quasi-compactness of the inclusion of an open of `Y` is inherited by its inverse images. -/
private lemma quasiCompact_preimage_snd (V : Y.left.Opens) [hV : QuasiCompact V.ι] (T : Over S) :
    QuasiCompact (pullback.snd T.hom Y.hom ⁻¹ᵁ V).ι :=
  MorphismProperty.of_isPullback (P := @QuasiCompact)
    (isPullback_morphismRestrict (pullback.snd T.hom Y.hom) V) hV

/-- Every point `z` of `T ×_S Y` lies in the image of the base change of a flat arrow of a given
fppf covering sieve of `T` over `S`. -/
private lemma exists_flat_arrow {R : Sieve T} (hR : R ∈ (Scheme.fppfTopology.over S) T)
    (z : ↥(pullback T.hom Y.hom)) : ∃ (Z : Over S) (g : Z ⟶ T), R g ∧
      Flat (((Over.fiberProduct S).obj Y).map g) ∧
        z ∈ Set.range (((Over.fiberProduct S).obj Y).map g) := by
  obtain ⟨Z, g, hflat, hg, y, hy⟩ := Scheme.exists_flat_mem_range_of_mem_fpqcTopology
    (Scheme.fppfTopology_le_fpqcTopology _ ((GrothendieckTopology.mem_over_iff _ _).mp hR))
    (pullback.fst T.hom Y.hom z)
  let G : Over.mk (g ≫ T.hom) ⟶ T := Over.homMk g
  have sq := Over.isPullback_fiberProduct_obj_map Y G
  obtain ⟨w, hw, -⟩ := Scheme.exists_preimage_of_isPullback sq z y hy.symm
  exact ⟨_, G, (Sieve.overEquiv_iff _ _).mp hg, MorphismProperty.of_isPullback sq.flip hflat, w, hw⟩

/-- **Bounds on poles are local for the fppf topology.** -/
theorem isLocal_isPoleBounded [∀ j, QuasiCompact (U j).ι]
    (hD : ∀ j, (D j).IsRelativeEffectiveCartier Y.hom) (hU : ∀ j, (D j).support.compl ≤ U j) :
    (isPoleBounded n U I J).IsLocal (Scheme.fppfTopology.over S) where
  prop_of_covering {T x R} hR h := by
    have := fun j ↦ isSchemeTheoreticallyDominant_preimage_snd (hD j) (hU j) T
    have := fun j ↦ quasiCompact_preimage_snd (U j) T
    choose Z g hg hflat hz using fun z ↦ exists_flat_arrow (Y := Y) hR z
    -- The values of `Over.fiberProduct S` are the fibre products `pullback T.hom Y.hom` by
    -- definition.
    have hflat' (z) : Flat (X := pullback (Z z).hom Y.hom) (Y := pullback T.hom Y.hom)
      (((Over.fiberProduct S).obj Y).map (g z)) := hflat z
    rw [isPoleBounded_prop_iff]
    refine (ModificationChain.isPoleBounded_iff_of_flat
      (U := fun j ↦ pullback.snd T.hom Y.hom ⁻¹ᵁ U j)
      (X' := fun z ↦ pullback (Z z).hom Y.hom)
      (W := fun z j ↦ pullback.snd (Z z).hom Y.hom ⁻¹ᵁ U j)
      (g := fun z ↦ ((Over.fiberProduct S).obj Y).map (g z)) (fun z ↦ ⟨z, hz z⟩) fun z j ↦
        preimage_snd_eq_preimage_fiberProduct_obj_map Y (g z) (U j)).mpr fun z ↦ ?_
    exact (isPoleBounded_prop_map_iff (g z) x).mp (h (g z) (hg z))

/-- **Bounds on poles are closed conditions.** Let `Y` be quasi-compact and locally of finite
presentation over `S`. If the modifications are defined on the complements of relative effective
Cartier divisors `D_j` which are finite over `S`, then the bounded points form a closed substack of
the stack of chains of modifications. -/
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
    isRelativeEffectiveCartier_comap_snd (hD j) T
  have : CompactSpace ↥(pullback T.hom Y.hom) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.fst T.hom Y.hom)
  have := fun j ↦ quasiCompact_preimage_snd (U j) T
  have := fun j ↦ isSchemeTheoreticallyDominant_preimage_snd (hD j) (hU j) T
  obtain ⟨m, hm⟩ := (C.eventually_isPoleBounded_pow (I := D')
    (fun j ↦ (hD' j).isEffectiveCartier.fg_ideal)
    fun j ↦ support_compl_comap_snd_le (hU j) T).exists
  have hpow (j : Fin k) := isRelativeEffectiveCartier_pow (hD' j) m
  have (j : Fin k) : LocallyOfFinitePresentation
      ((D' j ^ m).subschemeι ≫ pullback.fst T.hom Y.hom) :=
    locallyOfFinitePresentation_subschemeι_comp_of_isEffectiveCartier (hpow j).isEffectiveCartier
  have (j : Fin k) : IsFinite ((D' j ^ m).subschemeι ≫ pullback.fst T.hom Y.hom) := by
    have h := this j
    have hj := (D j).isFinite_comap_subschemeι_comp_of_isPullback sq
    rw [← Finset.card_fin m, ← Finset.prod_const] at h ⊢
    exact isFinite_prod_subschemeι_comp _ fun _ _ ↦ hj
  obtain ⟨K, hK⟩ := ModificationChain.exists_forall_isPoleBounded_pullback_iff
    (I := fun j ↦ (I j).comap (pullback.snd T.hom Y.hom))
    (J := fun j ↦ (J j).comap (pullback.snd T.hom Y.hom)) hpow hpow
    (ModificationChain.isPoleBounded_anti (fun _ ↦ mul_le_of_le_one_left bot_le le_top)
      (fun _ ↦ mul_le_of_le_one_left bot_le le_top) _ hm)
  refine ⟨K, fun T' r ↦ (isPoleBounded_prop_map_iff r x).trans ?_⟩
  have := fun j ↦ quasiCompact_preimage_snd (U j) T'
  have := fun j ↦ isSchemeTheoreticallyDominant_preimage_snd (hD j) (hU j) T'
  exact hK (X' := pullback T'.hom Y.hom) (Over.isPullback_fiberProduct_obj_map Y r)
    (W := fun j ↦ pullback.snd T'.hom Y.hom ⁻¹ᵁ U j) _

end modificationChainStack

namespace heckeStack

open ModificationChain (eventually_isPoleBounded_legsIdeal)

variable {B X : Scheme.{u}} {f : X ⟶ B} {I : Type w} [Fintype I] {k : ℕ} (p : I → Fin k)
  (n : ℕ) {S T : Over B} (x : I → (S ⟶ Over.mk f)) (a b : I → ℕ)

/-- For multiplicities `a` and `b`, the property of a point of the Hecke stack with legs `x_i` that
the poles of the modification `E_j ⤳ E_{j + 1}` are bounded by the multiple `∑ a_i Γ_{x_i}` of the
graphs of the legs with `p i = j`, and those of its inverse by `∑ b_i Γ_{x_i}`. -/
abbrev isPoleBounded : (heckeStack p n x).ObjectProperty :=
  modificationChainStack.isPoleBounded n (Y := Over.mk (pullback.fst S.hom f)) (legsCompl p x)
    (legsIdeal p x a) (legsIdeal p x b)

variable {p n x a b}

/-- Bounds on the poles are weaker for larger multiplicities. -/
lemma isPoleBounded_prop_mono {a' b' : I → ℕ} (ha : a ≤ a') (hb : b ≤ b')
    (T : LocallyDiscrete (Over S.left)ᵒᵖ) :
    (isPoleBounded p n x a b).prop T ≤ (isPoleBounded p n x a' b').prop T :=
  modificationChainStack.isPoleBounded_prop_anti (legsIdeal_antitone p x ha)
    (legsIdeal_antitone p x hb) T

variable [IsSeparated f] [SmoothOfRelativeDimension 1 f]

instance : (isPoleBounded p n x a b).IsClosedUnderMapObj :=
  modificationChainStack.isClosedUnderMapObj_isPoleBounded
    (isRelativeEffectiveCartier_legsIdeal p x a) (isRelativeEffectiveCartier_legsIdeal p x b)

instance : (isPoleBounded p n x a b).IsLocal (Scheme.fppfTopology.over S.left) :=
  modificationChainStack.isLocal_isPoleBounded (isRelativeEffectiveCartier_legsIdeal p x 1)
    fun j ↦ (compl_support_legsIdeal_one p x j).le

/-- **Points of the bounded Hecke stack.** A point of the Hecke stack over `t : T ⟶ S` has bounded
poles if and only if the corresponding chain of modifications on `T ×_B X` has poles bounded by the
multiples of the graphs of its legs `y_i = t ≫ x_i`. -/
theorem isPoleBounded_prop_iff (t : T ⟶ S) {y : I → (T ⟶ Over.mk f)} (hy : ∀ i, t ≫ x i = y i)
    (z : (heckeStack p n x).obj (.mk (op (Over.mk t.left)))) :
    (isPoleBounded p n x a b).prop _ z ↔ ModificationChain.isPoleBounded (legsIdeal p y a)
      (legsIdeal p y b) ((objEquiv p n t hy).functor.obj z).of := by
  obtain rfl : (fun i ↦ t ≫ x i) = y := funext hy
  let Y : Over S.left := Over.mk (pullback.fst S.hom f)
  let π := pullback.snd t.left (pullback.fst S.hom f)
  let φ := (pullbackFstBaseChangeIso f t).inv
  have (j : Fin k) : QuasiCompact (π ⁻¹ᵁ legsCompl p x j).ι :=
    modificationChainStack.quasiCompact_preimage_snd (Y := Y) (legsCompl p x j) (Over.mk t.left)
  have (j : Fin k) : IsSchemeTheoreticallyDominant (π ⁻¹ᵁ legsCompl p x j).ι :=
    modificationChainStack.isSchemeTheoreticallyDominant_preimage_snd (Y := Y)
      (isRelativeEffectiveCartier_legsIdeal p x 1 j) (compl_support_legsIdeal_one p x j).le
      (Over.mk t.left)
  have hcomap (a : I → ℕ) (j : Fin k) :
      legsIdeal p (fun i ↦ t ≫ x i) a j = ((legsIdeal p x a j).comap π).comap φ := by
    rw [legsIdeal_comp, ← Scheme.IdealSheafData.comap_comp, pullbackFstBaseChangeIso_inv_snd]
  rw [funext (hcomap a), funext (hcomap b), objEquiv_functor]
  -- The functor in `objEquiv_functor` is a composite, whose second factor is pullback along `φ`.
  exact (ModificationChain.isPoleBounded_iff_of_flat (A := PUnit.{1})
    (U := fun j ↦ π ⁻¹ᵁ legsCompl p x j) (g := fun _ ↦ φ) (fun z ↦ ⟨⟨⟩, φ.surjective z⟩)
    fun _ j ↦ (inv_preimage_preimage_legsCompl p t hy j).symm).trans (forall_const _)

variable (p n x a b) in
/-- The **bounded Hecke stack**: the substack of the points of the Hecke stack with legs `x_i` whose
modifications have poles bounded by the multiples `∑ a_i Γ_{x_i}` of the graphs of the legs, and
their inverses by `∑ b_i Γ_{x_i}`. -/
def boundedSubstack : Substack (StackInGroupoids.sigmaOver (heckeStack p n x)) :=
  Substack.ofObjectProperty (isPoleBounded p n x a b)

/-- The bounded Hecke stack is the substack given by the property `heckeStack.isPoleBounded`. -/
lemma boundedSubstack_def :
    boundedSubstack p n x a b = Substack.ofObjectProperty (isPoleBounded p n x a b) :=
  (rfl)

/-- A pair of `T ⟶ S` and a point of the Hecke stack over it lies in the bounded Hecke stack if and
only if the point has bounded poles. -/
@[simp]
lemma boundedSubstack_prop_iff {T : Scheme.{u}}
    (z : (StackInGroupoids.sigmaOver (heckeStack p n x)).toSchPseudofunctor.obj (.mk (op T))) :
    (boundedSubstack p n x a b).prop _ z ↔
      (isPoleBounded p n x a b).prop _ (Pseudofunctor.sigmaOver.Obj.fiber z) :=
  Substack.ofObjectProperty_prop_iff _ z

/-- The bounded Hecke stacks grow with the multiplicities. -/
@[gcongr]
lemma boundedSubstack_mono {a' b' : I → ℕ} (ha : a ≤ a') (hb : b ≤ b') :
    boundedSubstack p n x a b ≤ boundedSubstack p n x a' b' :=
  (Substack.ofObjectProperty_le_iff _).mpr (isPoleBounded_prop_mono ha hb)

/-- **The bounded Hecke stacks are closed substacks** of the Hecke stack, if the curve `f` is
quasi-compact. -/
theorem isClosed_boundedSubstack [QuasiCompact f] : (boundedSubstack p n x a b).IsClosed := by
  have := SmoothOfRelativeDimension.smooth 1 f
  have : QuasiCompact (Over.mk (pullback.fst S.hom f)).hom :=
    inferInstanceAs (QuasiCompact (pullback.fst S.hom f))
  have : LocallyOfFinitePresentation (Over.mk (pullback.fst S.hom f)).hom :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.fst S.hom f))
  have (j : Fin k) : IsFinite ((legsIdeal p x 1 j).subschemeι ≫
      (Over.mk (pullback.fst S.hom f)).hom) := isFinite_legsIdeal_subschemeι_comp p x 1 j
  exact modificationChainStack.isClosed_ofObjectProperty_isPoleBounded
    (Y := Over.mk (pullback.fst S.hom f)) (isRelativeEffectiveCartier_legsIdeal p x 1)
    fun j ↦ (compl_support_legsIdeal_one p x j).le

/-- **The bounded Hecke stacks exhaust the Hecke stack** on quasi-compact families: if `T ×_B X` is
quasi-compact, a point of the Hecke stack over `T` has poles bounded by `m ∑ Γ_{x_i}` for all
sufficiently large `m`. -/
theorem eventually_isPoleBounded_prop [CompactSpace ↥(pullback T.hom f)] (t : T ⟶ S)
    (z : (heckeStack p n x).obj (.mk (op (Over.mk t.left)))) :
    ∀ᶠ m : ℕ in Filter.atTop, (isPoleBounded p n x (fun _ ↦ m) fun _ ↦ m).prop _ z :=
  (eventually_isPoleBounded_legsIdeal (C := ((objEquiv p n t fun _ ↦ rfl).functor.obj z).of)).mono
    fun _ ↦ (isPoleBounded_prop_iff t (fun _ ↦ rfl) z).mpr

end heckeStack

end

end TauCeti.AlgebraicGeometry
