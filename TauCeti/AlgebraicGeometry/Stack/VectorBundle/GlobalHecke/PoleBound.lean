/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.BeilinsonDrinfeld.PoleBound
public import TauCeti.AlgebraicGeometry.Stack.VectorBundle.GlobalHecke
public import TauCeti.AlgebraicGeometry.Stack.VectorBundle.ModificationChain.PoleBound
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.SchematicDensity
import TauCeti.AlgebraicGeometry.Morphisms.QuasiCompact

/-!
# Bounded Hecke stacks of the general linear group

For a separated smooth curve `X` over `B` and legs `(x_i)_{i ∈ I}` over `S`, we define the substacks
`heckeStack.boundedSubstack p n x a b` of the Hecke stack, in which the poles of `E_j ⤳ E_{j + 1}`
are bounded by the multiple `∑ a_i Γ_{x_i}` of the graphs of the legs, and those of its inverse by
`∑ b_i Γ_{x_i}`, the sums being over the legs in the block `j`. They are closed if `X` is
quasi-compact over `B`. The case of the tautological legs gives the bounded parts of the global
Hecke stack `globalHecke f p n` over `X^I`.

These bounds are pole orders along the legs. They are coarser than bounds by dominant coweights, and
no algebraicity is claimed.

## Main declarations

* `TauCeti.AlgebraicGeometry.heckeStack.isPoleBounded_prop_iff`: the points of the Hecke stack with
  bounded poles, as chains of modifications along the graphs of the legs;
* `TauCeti.AlgebraicGeometry.heckeStack.boundedSubstack`,
  `TauCeti.AlgebraicGeometry.heckeStack.isClosed_boundedSubstack`: the bounded Hecke stack, and that
  it is a closed substack of the Hecke stack if `X` is quasi-compact over `B`;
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

instance : (isPoleBounded p n x a b).IsLocal (Scheme.fpqcTopology.over S.left) :=
  modificationChainStack.isLocal_isPoleBounded (isRelativeEffectiveCartier_legsIdeal p x 1)
    fun j ↦ (compl_support_legsIdeal_one p x j).le

instance : (isPoleBounded p n x a b).IsLocal (Scheme.fppfTopology.over S.left) :=
  .of_le (GrothendieckTopology.over_mono Scheme.fppfTopology_le_fpqcTopology S.left)

/-- **Points of the bounded Hecke stack.** A point of the Hecke stack over `t : T ⟶ S` has bounded
poles if and only if the corresponding chain of modifications on `T ×_B X` has poles bounded by the
multiples of the graphs of its legs `y_i = t ≫ x_i`. -/
theorem isPoleBounded_prop_iff (t : T ⟶ S) {y : I → (T ⟶ Over.mk f)} (hy : ∀ i, t ≫ x i = y i)
    (z : (heckeStack p n x).obj (.mk (op (Over.mk t.left)))) :
    (isPoleBounded p n x a b).prop _ z ↔ ModificationChain.isPoleBounded (legsIdeal p y a)
      (legsIdeal p y b) ((objEquiv p n t hy).functor.obj z).of := by
  obtain rfl : (fun i ↦ t ≫ x i) = y := funext hy
  let π := pullback.snd t.left (pullback.fst S.hom f)
  let φ := (pullbackFstBaseChangeIso f t).inv
  have (j : Fin k) : IsSchemeTheoreticallyDominant (π ⁻¹ᵁ legsCompl p x j).ι :=
    (isRelativeEffectiveCartier_legsIdeal p x 1 j).isSchemeTheoreticallyDominant_preimage_ι
      (IsPullback.of_hasPullback t.left (pullback.fst S.hom f)).flip
      (compl_support_legsIdeal_one p x j).le
  have hcomap (a : I → ℕ) (j : Fin k) :
      legsIdeal p (fun i ↦ t ≫ x i) a j = ((legsIdeal p x a j).comap π).comap φ := by
    rw [legsIdeal_comp, ← Scheme.IdealSheafData.comap_comp, pullbackFstBaseChangeIso_inv_snd]
  rw [funext (hcomap a), funext (hcomap b), objEquiv_functor]
  -- The functor in `objEquiv_functor` is a composite, whose second factor is pullback along `φ`,
  -- and `π` is the projection in `isPoleBounded_prop_iff` for `Over.mk t.left`, by definition.
  refine (modificationChainStack.isPoleBounded_prop_iff (T := Over.mk t.left) z).trans ?_
  exact (ModificationChain.isPoleBounded_iff_of_flat (A := PUnit.{1})
    (U := fun j ↦ π ⁻¹ᵁ legsCompl p x j) (g := fun _ ↦ φ) (fun z ↦ ⟨⟨⟩, φ.surjective z⟩)
    fun _ j ↦ (inv_preimage_preimage_legsCompl p t hy j).symm).trans (forall_const _)

variable (p n x a b) in
/-- The **bounded Hecke stack**: the substack of the points of the Hecke stack with legs `x_i` for
which, for every `j`, the poles of `E_j ⤳ E_{j + 1}` are bounded by the multiple `∑ a_i Γ_{x_i}` of
the graphs of the legs, and those of its inverse by `∑ b_i Γ_{x_i}`, the sums being over the legs in
the block `j`. -/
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
