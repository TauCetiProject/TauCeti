/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothGoodCover.CircleBundle.Smoothing
public import TauCeti.Topology.VectorBundle.SpinStructure.IsoClass
public import TauCeti.Topology.VectorBundle.SpinStructure.Twist.Basic
public import TauCeti.Topology.VectorBundle.SpinStructure.Twist.Transitive

/-!
# The `H²(M; ℤ)` torsor of `Spinᶜ` structures

Let `V` be a vector bundle with fibre metrics over a Hausdorff, second countable, finite-dimensional
manifold `M` without boundary. A principal circle bundle `L` twists a `Spinᶜ` structure `s` on `V`
to `s.twist L` (`TauCeti.SpinCStructure.twist`), without changing the orientation induced on `V`.
This file shows that twisting makes the isomorphism classes of `Spinᶜ` structures with a fixed
induced orientation a torsor under `H²(M; ℤ)`, when there are any.

**The action.** Every class `a` of `H²(M; ℤ)` is the transition class
(`TauCeti.circleBundleTransitionClass`) of a smooth principal circle bundle `L`, and `a` acts by
`[s] ↦ [s.twist L]` on isomorphism classes (`TauCeti.SpinCStructure.IsoClass`). The twists of `s` by
`L` and `L'` are isomorphic exactly when `L` and `L'` have the same transition class
(`TauCeti.SpinCStructure.nonempty_twist_equiv_twist_iff`). So the action is well defined
(`TauCeti.SpinCStructure.isoClassAddAction`) and free. It is an action because twisting by `L` and
then by `L'` is twisting by `L ⊗ L'`, whose transition class is the sum of those of `L` and `L'`.

**Transitivity.** Two `Spinᶜ` structures which induce the same orientation differ by the twist by a
topological principal circle bundle
(`TauCeti.SpinCStructure.exists_twist_equiv_iff_fiberOrientation_eq`), which is equivalent to a
smooth one (`TauCeti.exists_contMDiffFiberBundle_equiv`).

The action is free without a torsion hypothesis: twisting by a bundle whose transition class is a
nonzero torsion class also changes the isomorphism class. The effect of twisting on the first Chern
class of the determinant line is `TauCeti.SpinCStructure.firstChernClass_twist`, stated with the
first Chern class of the Hermitian line associated with `L`. For the action of `H²(M; ℤ)` over a
compact manifold it is computed in
`TauCeti.Geometry.Manifold.VectorBundle.SpinC.Torsor.FirstChernClass`.

The model with corners cannot be inferred from `H²(M; ℤ)`, so the action and the torsor are
definitions with the model as an explicit argument, not global instances.

## Main definitions

* `TauCeti.SpinCStructure.isoClassAddAction`: the action of `H²(M; ℤ)` by twisting.
* `TauCeti.SpinCStructure.isoClassFiberOrientationAddAction`: the action on classes with a fixed
  orientation.
* `TauCeti.SpinCStructure.isoClassAddTorsor`: the torsor of classes with a fixed orientation.

## Main results

* `TauCeti.SpinCStructure.nonempty_twist_equiv_twist_iff`: twists of a `Spinᶜ` structure are
  isomorphic exactly when the twisting bundles have the same transition class.
* `TauCeti.SpinCStructure.existsUnique_vadd_eq`: two `Spinᶜ` structures inducing the same
  orientation differ by a unique class of `H²(M; ℤ)`.

## References

* D. Salamon, *Spin Geometry and Seiberg–Witten Invariants*, §5.2, Theorem 5.8.
-/

public section

noncomputable section

open Bundle CategoryTheory Module TopologicalSpace
open TauCeti.PrincipalBundle
open TauCeti.OrthonormalFrameLift.IsoClass (mk_eq_mk_iff fiberOrientation_mk)
open scoped ContDiff Manifold

namespace TauCeti

namespace SpinCStructure

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*}
  [TopologicalSpace HM] {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  {F : Type*} {V : M → Type} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] {n : ℕ} [NeZero n]

/-- The group `H²(M; ℤ)` of singular cohomology classes, in which transition classes of principal
circle bundles take values. -/
local macro "H²(" M:term "; " "ℤ" ")" : term =>
  `((forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).obj
    (TopCat.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) (TopCat.of $M) 2))

/-! ### Twists by circle bundles with given transition classes -/

variable [NormedAddCommGroup F] [NormedSpace ℝ F] [FiberBundle F V] [VectorBundle ℝ F V]
  (IM : ModelWithCorners ℝ EM HM) [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] [T2Space M]
  [SecondCountableTopology M] [IM.Boundaryless]

section Twist

variable (L : M → Type) [TopologicalSpace (TotalSpace Circle L)] [∀ x, TopologicalSpace (L x)]
  [FiberBundle Circle L] [∀ x, MulAction Circleᵐᵒᵖ (L x)] [PrincipalBundle Circle L]
  (L' : M → Type) [TopologicalSpace (TotalSpace Circle L')] [∀ x, TopologicalSpace (L' x)]
  [FiberBundle Circle L'] [∀ x, MulAction Circleᵐᵒᵖ (L' x)] [PrincipalBundle Circle L']

variable [ContMDiffFiberBundle ∞ Circle L IM (𝓡 1)] [ContMDiffFiberBundle ∞ Circle L' IM (𝓡 1)]

/-- **Twists are classified by the transition class of the twisting bundle.** The twists of a
`Spinᶜ` structure `s` by smooth principal circle bundles `L` and `L'` are isomorphic exactly when
`L` and `L'` have the same transition class in `H²(M; ℤ)`. Torsion classes are included. -/
theorem nonempty_twist_equiv_twist_iff (s : SpinCStructure F V n) :
    Nonempty ((s.twist L).Equiv (s.twist L')) ↔
      circleBundleTransitionClass L IM = circleBundleTransitionClass L' IM := by
  refine ⟨fun ⟨φ⟩ ↦ ?_, fun h ↦ ?_⟩
  · -- Twist further by the dual of `L'`, which cancels `L'`.
    have h₀ : circleBundleTransitionClass (Tensor Circle L' (Inverse Circle L')) IM = 0 := by simp
    obtain ⟨φ₁⟩ := (s.nonempty_twist_equiv_self_iff (Tensor Circle L' (Inverse Circle L'))).2
      ((circleBundleTransitionClass_eq_zero_iff_nonempty_globalTrivialization IM _).1 h₀)
    let φ₂ := twistEquiv φ (.refl Circle (Inverse Circle L'))
    have h₁ := (circleBundleTransitionClass_eq_zero_iff_nonempty_globalTrivialization IM _).2
      ((s.nonempty_twist_equiv_self_iff (Tensor Circle L (Inverse Circle L'))).1
        ⟨(s.twistTwistTensorEquiv L (Inverse Circle L')).symm.trans
          (φ₂.trans ((s.twistTwistTensorEquiv L' (Inverse Circle L')).trans φ₁))⟩)
    rwa [circleBundleTransitionClass_tensor, circleBundleTransitionClass_inverse, ← sub_eq_add_neg,
      sub_eq_zero] at h₁
  · obtain ⟨ψ⟩ := (circleBundleTransitionClass_eq_iff_nonempty_equiv IM L L').1 h
    exact ⟨twistEquiv (.refl s) ψ⟩

/-- The twist of `s` by a smooth principal circle bundle is isomorphic to `s` exactly when the
transition class of the bundle vanishes. -/
theorem nonempty_twist_equiv_self_iff_circleBundleTransitionClass_eq_zero
    (s : SpinCStructure F V n) :
    Nonempty ((s.twist L).Equiv s) ↔ circleBundleTransitionClass L IM = 0 :=
  (s.nonempty_twist_equiv_self_iff L).trans
    (circleBundleTransitionClass_eq_zero_iff_nonempty_globalTrivialization IM L).symm

end Twist

/-! ### The action of `H²(M; ℤ)` -/

/-- The twists of the structures in a class `c` by the smooth principal circle bundles of transition
class `a` form one class. -/
private theorem existsUnique_twistClass (a : H²(M; ℤ)) (c : IsoClass F V n) :
    ∃! d : IsoClass F V n, ∀ (L : M → Type) [TopologicalSpace (TotalSpace Circle L)]
      [∀ x, TopologicalSpace (L x)] [FiberBundle Circle L] [∀ x, MulAction Circleᵐᵒᵖ (L x)]
      [PrincipalBundle Circle L] [ContMDiffFiberBundle ∞ Circle L IM (𝓡 1)]
      (s : SpinCStructure F V n), circleBundleTransitionClass L IM = a → c = .mk s →
        d = .mk (s.twist L) := by
  obtain ⟨t, rfl⟩ := IsoClass.exists_mk_eq c
  obtain ⟨Q, _, _, _, _, _, _, rfl⟩ := exists_circleBundleTransitionClass_eq IM a
  refine ⟨.mk (t.twist Q), fun L _ _ _ _ _ _ s hL hs ↦ ?_, fun d hd ↦ hd Q t rfl rfl⟩
  obtain ⟨φ⟩ := mk_eq_mk_iff.1 hs.symm
  obtain ⟨ψ⟩ := (circleBundleTransitionClass_eq_iff_nonempty_equiv IM L Q).1 hL
  exact (mk_eq_mk_iff.2 ⟨twistEquiv φ ψ⟩).symm

/-- The class of the twists of the structures in `c` by circle bundles of transition class `a`. -/
private def twistClass (a : H²(M; ℤ)) (c : IsoClass F V n) : IsoClass F V n :=
  (existsUnique_twistClass IM a c).choose

/-- The twist of the class of `s` by the transition class of a smooth principal circle bundle `L` is
the class of `s.twist L`. -/
private theorem twistClass_mk (L : M → Type) [TopologicalSpace (TotalSpace Circle L)]
    [∀ x, TopologicalSpace (L x)] [FiberBundle Circle L] [∀ x, MulAction Circleᵐᵒᵖ (L x)]
    [PrincipalBundle Circle L] [ContMDiffFiberBundle ∞ Circle L IM (𝓡 1)]
    (s : SpinCStructure F V n) :
    twistClass IM (circleBundleTransitionClass L IM) (.mk s) = .mk (s.twist L) :=
  (existsUnique_twistClass IM _ _).choose_spec.1 L s rfl rfl

/-- Twisting by the zero class changes no class of `Spinᶜ` structures. -/
private theorem twistClass_zero (c : IsoClass F V n) : twistClass IM (0 : H²(M; ℤ)) c = c := by
  obtain ⟨s, rfl⟩ := IsoClass.exists_mk_eq c
  obtain ⟨Q, _, _, _, _, _, _, hQ⟩ := exists_circleBundleTransitionClass_eq IM (0 : H²(M; ℤ))
  rw [← hQ, twistClass_mk]
  exact mk_eq_mk_iff.2
    ((s.nonempty_twist_equiv_self_iff_circleBundleTransitionClass_eq_zero IM Q).2 hQ)

/-- Twisting by a sum of classes is twisting by one and then by the other. -/
private theorem twistClass_add (a b : H²(M; ℤ)) (c : IsoClass F V n) :
    twistClass IM (a + b) c = twistClass IM a (twistClass IM b c) := by
  obtain ⟨s, rfl⟩ := IsoClass.exists_mk_eq c
  obtain ⟨P, _, _, _, _, _, _, rfl⟩ := exists_circleBundleTransitionClass_eq IM a
  obtain ⟨Q, _, _, _, _, _, _, rfl⟩ := exists_circleBundleTransitionClass_eq IM b
  rw [add_comm, ← circleBundleTransitionClass_tensor, twistClass_mk, twistClass_mk, twistClass_mk]
  exact mk_eq_mk_iff.2 ⟨(s.twistTwistTensorEquiv Q P).symm⟩

/-- **The action of `H²(M; ℤ)` on isomorphism classes of `Spinᶜ` structures** by twisting: the
transition class of a smooth principal circle bundle `L` sends the class of `s` to that of
`s.twist L` (`TauCeti.SpinCStructure.circleBundleTransitionClass_vadd_mk`). It is not an instance,
since the model with corners cannot be inferred. -/
@[implicit_reducible]
def isoClassAddAction : AddAction (H²(M; ℤ)) (IsoClass F V n) where
  vadd := twistClass IM
  zero_vadd := twistClass_zero IM
  add_vadd := twistClass_add IM

/-- The transition class of a smooth principal circle bundle `L` acts on classes of `Spinᶜ`
structures by twisting by `L`. -/
@[simp]
theorem circleBundleTransitionClass_vadd_mk (L : M → Type) [TopologicalSpace (TotalSpace Circle L)]
    [∀ x, TopologicalSpace (L x)] [FiberBundle Circle L] [∀ x, MulAction Circleᵐᵒᵖ (L x)]
    [PrincipalBundle Circle L] [ContMDiffFiberBundle ∞ Circle L IM (𝓡 1)]
    (s : SpinCStructure F V n) :
    letI := isoClassAddAction IM (F := F) (V := V) (n := n)
    circleBundleTransitionClass L IM +ᵥ OrthonormalFrameLift.IsoClass.mk s = .mk (s.twist L) :=
  twistClass_mk IM L s

/-- The action of `H²(M; ℤ)` on classes of `Spinᶜ` structures preserves the induced orientation. -/
@[simp]
theorem fiberOrientation_vadd (a : H²(M; ℤ)) (c : IsoClass F V n)
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n)) :
    letI := isoClassAddAction IM (F := F) (V := V) (n := n)
    (a +ᵥ c).fiberOrientation det_toSpecialOrthogonal_pos o =
      c.fiberOrientation det_toSpecialOrthogonal_pos o := by
  obtain ⟨s, rfl⟩ := IsoClass.exists_mk_eq c
  obtain ⟨Q, _, _, _, _, _, _, rfl⟩ := exists_circleBundleTransitionClass_eq IM a
  ext1 x
  rw [circleBundleTransitionClass_vadd_mk, fiberOrientation_mk, fiberOrientation_mk,
    fiberOrientation_twist]

/-- **The action of `H²(M; ℤ)` on classes of `Spinᶜ` structures is free**, torsion classes
included. -/
theorem vadd_left_injective (c : IsoClass F V n) :
    letI := isoClassAddAction IM (F := F) (V := V) (n := n)
    Function.Injective fun a : H²(M; ℤ) ↦ a +ᵥ c := by
  intro a b hab
  obtain ⟨s, rfl⟩ := IsoClass.exists_mk_eq c
  obtain ⟨P, _, _, _, _, _, _, rfl⟩ := exists_circleBundleTransitionClass_eq IM a
  obtain ⟨Q, _, _, _, _, _, _, rfl⟩ := exists_circleBundleTransitionClass_eq IM b
  simp only [circleBundleTransitionClass_vadd_mk] at hab
  exact (nonempty_twist_equiv_twist_iff IM P Q s).1 (mk_eq_mk_iff.1 hab)

/-- The action of `H²(M; ℤ)` by twisting on the isomorphism classes of `Spinᶜ` structures which
induce a given orientation `σ` of `V`. It is not an instance, since the model with corners cannot
be inferred. -/
@[implicit_reducible]
def isoClassFiberOrientationAddAction (o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n))
    (σ : ∀ x, Orientation ℝ (V x) (Fin n)) :
    AddAction (H²(M; ℤ))
      {c : IsoClass F V n // c.fiberOrientation det_toSpecialOrthogonal_pos o = σ} :=
  letI := isoClassAddAction IM (F := F) (V := V) (n := n)
  { vadd a c := ⟨a +ᵥ c.val, (fiberOrientation_vadd IM a c.val o).trans c.property⟩
    zero_vadd c := Subtype.ext (zero_vadd _ c.val)
    add_vadd a b c := Subtype.ext (add_vadd a b c.val) }

/-- The action on `Spinᶜ` structures with a fixed orientation is the action on classes. -/
@[simp]
theorem coe_vadd_isoClassFiberOrientationAddAction
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n)) (σ : ∀ x, Orientation ℝ (V x) (Fin n))
    (a : H²(M; ℤ))
    (c : {c : IsoClass F V n // c.fiberOrientation det_toSpecialOrthogonal_pos o = σ}) :
    letI := isoClassAddAction IM (F := F) (V := V) (n := n)
    letI := isoClassFiberOrientationAddAction IM (F := F) o σ
    (a +ᵥ c).val = a +ᵥ c.val :=
  (rfl)

/-! ### The torsor -/

section Torsor

variable [ContinuousFiberNorm F V] (o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n))

/-- **`Spinᶜ` structures inducing the same orientation differ by a smooth twist.** If `s` and `t`
induce the same orientation, then `t` is isomorphic to the twist of `s` by a smooth principal circle
bundle. -/
theorem exists_contMDiff_twist_equiv_of_fiberOrientation_eq (s t : SpinCStructure F V n)
    (h : ∀ x, s.fiberOrientation o x = t.fiberOrientation o x) :
    ∃ (Q : M → Type) (_ : TopologicalSpace (TotalSpace Circle Q))
      (_ : ∀ x, TopologicalSpace (Q x)) (_ : FiberBundle Circle Q)
      (_ : ∀ x, MulAction Circleᵐᵒᵖ (Q x)) (_ : PrincipalBundle Circle Q)
      (_ : ContMDiffFiberBundle ∞ Circle Q IM (𝓡 1)), Nonempty ((s.twist Q).Equiv t) := by
  obtain ⟨L, _, _, _, _, _, ⟨φ⟩⟩ := (exists_twist_equiv_iff_fiberOrientation_eq s t o).2 h
  obtain ⟨Q, i₁, i₂, i₃, i₄, i₅, i₆, ⟨ψ⟩⟩ := exists_contMDiffFiberBundle_equiv IM L
  exact ⟨Q, i₁, i₂, i₃, i₄, i₅, i₆, ⟨(twistEquiv (.refl s) ψ.symm).trans φ⟩⟩

/-- **Two classes of `Spinᶜ` structures inducing the same orientation differ by a unique class of
`H²(M; ℤ)`.** -/
theorem existsUnique_vadd_eq {c d : IsoClass F V n}
    (h : c.fiberOrientation det_toSpecialOrthogonal_pos o =
      d.fiberOrientation det_toSpecialOrthogonal_pos o) :
    letI := isoClassAddAction IM (F := F) (V := V) (n := n)
    ∃! a : H²(M; ℤ), a +ᵥ c = d := by
  obtain ⟨s, rfl⟩ := IsoClass.exists_mk_eq c
  obtain ⟨t, rfl⟩ := IsoClass.exists_mk_eq d
  rw [fiberOrientation_mk, fiberOrientation_mk] at h
  obtain ⟨Q, _, _, _, _, _, _, hQ⟩ :=
    exists_contMDiff_twist_equiv_of_fiberOrientation_eq IM o s t (congrFun h)
  refine existsUnique_of_exists_of_unique ⟨circleBundleTransitionClass Q IM, ?_⟩
    fun a b ha hb ↦ vadd_left_injective IM (.mk s) (ha.trans hb.symm)
  rw [circleBundleTransitionClass_vadd_mk]
  exact mk_eq_mk_iff.2 hQ

/-- **The `H²(M; ℤ)` torsor of `Spinᶜ` structures.** Over a Hausdorff, second countable,
finite-dimensional manifold without boundary, the isomorphism classes of `Spinᶜ` structures on `V`
which induce a given orientation `σ` of `V` form a torsor under `H²(M; ℤ)`, acting by twisting, when
there are any. It is not an instance, since the model with corners cannot be inferred. -/
@[implicit_reducible]
def isoClassAddTorsor (σ : ∀ x, Orientation ℝ (V x) (Fin n))
    [hne : Nonempty {c : IsoClass F V n // c.fiberOrientation det_toSpecialOrthogonal_pos o = σ}] :
    AddTorsor (H²(M; ℤ))
      {c : IsoClass F V n // c.fiberOrientation det_toSpecialOrthogonal_pos o = σ} :=
  letI := isoClassAddAction IM (F := F) (V := V) (n := n)
  { isoClassFiberOrientationAddAction IM o σ with
    vsub d c := (existsUnique_vadd_eq IM o (c.property.trans d.property.symm)).choose
    nonempty := hne
    vsub_vadd' d c := Subtype.ext
      (existsUnique_vadd_eq IM o (c.property.trans d.property.symm)).choose_spec.1
    vadd_vsub' a c := vadd_left_injective IM c.val
      (existsUnique_vadd_eq IM o (c.property.trans
        ((fiberOrientation_vadd IM a c.val o).trans c.property).symm)).choose_spec.1 }

/-- The action in the torsor of `Spinᶜ` structures with a fixed orientation is the action on
classes. -/
@[simp]
theorem coe_vadd_isoClassAddTorsor (σ : ∀ x, Orientation ℝ (V x) (Fin n))
    [Nonempty {c : IsoClass F V n // c.fiberOrientation det_toSpecialOrthogonal_pos o = σ}]
    (a : H²(M; ℤ))
    (c : {c : IsoClass F V n // c.fiberOrientation det_toSpecialOrthogonal_pos o = σ}) :
    letI := isoClassAddAction IM (F := F) (V := V) (n := n)
    letI := isoClassAddTorsor IM (F := F) o σ
    (a +ᵥ c).val = a +ᵥ c.val :=
  (rfl)

end Torsor

end SpinCStructure

end TauCeti
