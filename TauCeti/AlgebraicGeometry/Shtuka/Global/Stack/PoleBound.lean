/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Shtuka.Global.PoleBound
public import TauCeti.AlgebraicGeometry.Shtuka.Global.Stack.Basic
public import TauCeti.AlgebraicGeometry.Stack.VectorBundle.GlobalHecke.PoleBound

/-!
# The bounded stacks of global shtukas

Let `k` be a finite field, let `f : X ⟶ Spec k` be separated and smooth of relative dimension one,
and let `(x_i)_{i ∈ I}` be legs over a scheme `S` over `k`. For multiplicities `b` and `b'` at the
legs, this file defines the substack of the stack `shtukaStack ha c n x` of global shtukas in which
the poles of the modification `E_j ⤳ E_{j + 1}` are bounded by the divisor `∑ b_i Γ_{x_i}`, and
those of its inverse by `∑ b'_i Γ_{x_i}`, the sums being over the legs in the block `j`. It is the
inverse image of the bounded Hecke stack, that is, its fibre product with the stack of global
shtukas over the Hecke stack, and it is a closed substack if `X` is quasi-compact. The case of the
tautological legs is the bounded part of the moduli stack `globalShtukaStack f ha c n` over `X^I`.

These bounds are pole orders along the legs. They are coarser than bounds by dominant coweights, and
no algebraicity is claimed.

## Main declarations

* `TauCeti.AlgebraicGeometry.shtukaStack.isPoleBounded`: the points of the stack of global shtukas
  with bounded poles;
* `TauCeti.AlgebraicGeometry.shtukaStack.isPoleBounded_prop_iff`: these are the points whose global
  shtuka satisfies `TauCeti.AlgebraicGeometry.GlobalShtuka.isPoleBounded`;
* `TauCeti.AlgebraicGeometry.shtukaStack.boundedSubstack`,
  `TauCeti.AlgebraicGeometry.shtukaStack.comap_boundedSubstack`: the bounded substack, as the
  inverse image of the bounded Hecke stack;
* `TauCeti.AlgebraicGeometry.shtukaStack.isClosed_boundedSubstack`: it is a closed substack if
  `X` is quasi-compact.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Section 2.
-/

public section

open CategoryTheory Limits Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

universe w u

namespace TauCeti.AlgebraicGeometry.shtukaStack

open _root_.AlgebraicGeometry

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {S T : Over (Spec (.of k))}
  {I : Type w} [Fintype I] {m : ℕ} (ha : Nat.card k = p ^ a) (c : I → Fin m) (n : ℕ)
  (x : I → (S ⟶ Over.mk f)) (b b' : I → ℕ)

/-- The property of a point of the stack of global shtukas with legs `x_i` that, for every `j`, the
poles of `E_j ⤳ E_{j + 1}` are bounded by the divisor `∑ b_i Γ_{x_i}`, and those of its inverse by
`∑ b'_i Γ_{x_i}`, the sums being over the legs in the block `j`. -/
abbrev isPoleBounded : (shtukaStack ha c n x).ObjectProperty :=
  (heckeStack.isPoleBounded c n x b b').inverseImage (chain ha c n x)

variable {ha c n x b b'}

/-- Bounds on the poles are weaker for larger multiplicities. -/
lemma isPoleBounded_prop_mono {b₁ b₁' : I → ℕ} (hb : b ≤ b₁) (hb' : b' ≤ b₁')
    (T : LocallyDiscrete (Over S.left)ᵒᵖ) :
    (isPoleBounded ha c n x b b').prop T ≤ (isPoleBounded ha c n x b₁ b₁').prop T :=
  fun _ hz ↦ (Pseudofunctor.ObjectProperty.inverseImage_prop_iff _ _ _).mpr <|
    heckeStack.isPoleBounded_prop_mono hb hb' T _ <|
      (Pseudofunctor.ObjectProperty.inverseImage_prop_iff _ _ _).mp hz

variable [IsSeparated f]

/-- **Points of the bounded stack of global shtukas.** A point of the stack over `t : T ⟶ S` has
bounded poles if and only if the corresponding global shtuka over `T` has poles bounded by the same
multiplicities at its legs `y_i = t ≫ x_i`. -/
theorem isPoleBounded_prop_iff (t : T ⟶ S) {y : I → (T ⟶ Over.mk f)} (hy : ∀ i, t ≫ x i = y i)
    (z : (shtukaStack ha c n x).obj (.mk (op (Over.mk t.left)))) :
    (isPoleBounded ha c n x b b').prop _ z ↔
      GlobalShtuka.isPoleBounded b b' ((objEquiv ha c n t hy).functor.obj z).of := by
  rw [GlobalShtuka.isPoleBounded_iff, objEquiv_functor_obj_chain,
    Pseudofunctor.ObjectProperty.inverseImage_prop_iff]
  exact heckeStack.isPoleBounded_prop_iff t hy _

variable [SmoothOfRelativeDimension 1 f]

variable (ha c n x b b') in
/-- The **bounded stack of global shtukas**: the substack of the points of the stack of global
shtukas with legs `x_i` for which, for every `j`, the poles of `E_j ⤳ E_{j + 1}` are bounded by the
divisor `∑ b_i Γ_{x_i}`, and those of its inverse by `∑ b'_i Γ_{x_i}`, the sums being over the legs
in the block `j`. -/
def boundedSubstack : Substack (StackInGroupoids.sigmaOver (shtukaStack ha c n x)) :=
  Substack.ofObjectProperty (isPoleBounded ha c n x b b')

/-- The bounded stack of global shtukas is the substack given by the property
`shtukaStack.isPoleBounded`. -/
lemma boundedSubstack_def :
    boundedSubstack ha c n x b b' = Substack.ofObjectProperty (isPoleBounded ha c n x b b') :=
  (rfl)

/-- A pair of `T ⟶ S` and a point of the stack of global shtukas over it lies in the bounded stack
if and only if the point has bounded poles. -/
@[simp]
lemma boundedSubstack_prop_iff {T : Scheme.{u}}
    (z : (StackInGroupoids.sigmaOver (shtukaStack ha c n x)).toSchPseudofunctor.obj
      (.mk (op T))) : (boundedSubstack ha c n x b b').prop _ z ↔
        (isPoleBounded ha c n x b b').prop _ (Pseudofunctor.sigmaOver.Obj.fiber z) :=
  Substack.ofObjectProperty_prop_iff _ z

/-- The bounded stacks of global shtukas grow with the multiplicities. -/
@[gcongr]
lemma boundedSubstack_mono {b₁ b₁' : I → ℕ} (hb : b ≤ b₁) (hb' : b' ≤ b₁') :
    boundedSubstack ha c n x b b' ≤ boundedSubstack ha c n x b₁ b₁' :=
  (Substack.ofObjectProperty_le_iff _).mpr (isPoleBounded_prop_mono hb hb')

variable (ha c n x b b') in
/-- The bounded stack of global shtukas is the inverse image of the bounded Hecke stack under the
projection which sends a shtuka to its chain of modifications. -/
@[simp]
theorem comap_boundedSubstack :
    (heckeStack.boundedSubstack c n x b b').comap
        (X := StackInGroupoids.sigmaOver (heckeStack c n x))
        (Y := StackInGroupoids.sigmaOver (shtukaStack ha c n x))
        (Pseudofunctor.sigmaOver.mapStrongTrans (chain ha c n x)) =
      boundedSubstack ha c n x b b' := by
  rw [heckeStack.boundedSubstack_def, boundedSubstack_def]
  exact Substack.comap_ofObjectProperty _ _

/-- **The bounded stacks of global shtukas are closed substacks**, if the curve `X` is
quasi-compact. -/
theorem isClosed_boundedSubstack [QuasiCompact f] :
    (boundedSubstack ha c n x b b').IsClosed := by
  rw [← comap_boundedSubstack]
  exact heckeStack.isClosed_boundedSubstack.comap _

/-- **The bounded stacks exhaust the stack of global shtukas** on quasi-compact families: if `T × X`
is quasi-compact, a point over `T` has poles bounded by `N ∑ Γ_{x_i}` for all sufficiently large
`N`. -/
theorem eventually_isPoleBounded_prop [CompactSpace ↥(pullback T.hom f)] (t : T ⟶ S)
    (z : (shtukaStack ha c n x).obj (.mk (op (Over.mk t.left)))) :
    ∀ᶠ N : ℕ in Filter.atTop, (isPoleBounded ha c n x (fun _ ↦ N) fun _ ↦ N).prop _ z :=
  (heckeStack.eventually_isPoleBounded_prop t _).mono fun _ ↦
    (Pseudofunctor.ObjectProperty.inverseImage_prop_iff _ _ _).mpr

end

end TauCeti.AlgebraicGeometry.shtukaStack
