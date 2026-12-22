/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Geometry.Manifold.ContMDiff.Holder.Comp.PositiveOrder
import TauCeti.Geometry.Manifold.ContMDiff.Holder.Inverse

/-!
# Hölder diffeomorphisms

A `C^{k,α}` diffeomorphism `HolderDiffeomorph I J M N k α` between manifolds with corners is a
`C^k` diffeomorphism `M ≃ₘ^k⟮I, J⟯ N` that is `C^{k,α}` (`TauCeti.ContMDiffHolder`) and whose
inverse is `C^{k,α}`. A `C^{1+α}` diffeomorphism is a `HolderDiffeomorph I J M N 1 α`.

They come with the identity `HolderDiffeomorph.refl` (for `α ≤ 1`), the inverse
`HolderDiffeomorph.symm`, and, for `1 ≤ k` and `α ≤ 1`, the composite `HolderDiffeomorph.trans`,
which uses the composition of `C^{k,α}` maps `TauCeti.ContMDiffHolder.comp`. For `k = 0` and
`0 < α < 1` the composite of two `α`-Hölder maps is in general only `α²`-Hölder, so no `trans` is
defined there.

For `1 ≤ k` and `α ≤ 1`, the inverse of a `C^k` diffeomorphism that is `C^{k,α}` is `C^{k,α}`
(`Diffeomorph.contMDiffHolder_symm`, pointwise `Diffeomorph.contMDiffHolderAt_symm`), so such a
diffeomorphism is a `C^{k,α}` diffeomorphism (`TauCeti.HolderDiffeomorph.ofContMDiffHolder`). This
is the Hölder regularity of local inverses, `TauCeti.ContMDiffHolderAt.of_local_inverse`, at
boundary and corner points alike.

Every `C^n` diffeomorphism with `k + 1 ≤ n` (for instance a smooth one) is a
`C^{k,α}` diffeomorphism for `α ≤ 1` (`Diffeomorph.toHolderDiffeomorph`). Under `Fact (1 ≤ k)`
and `Fact (α ≤ 1)`, the `C^{k,α}` self-diffeomorphisms of `M` form a group
(`HolderDiffeomorph.instGroup`), with `f * g = g.trans f` as for `Diffeomorph`.
-/

public noncomputable section

open scoped ContDiff Manifold NNReal Topology

namespace TauCeti

variable {E E' E'' H H' H'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {K : ModelWithCorners ℝ E'' H''}
  {M N P : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
  [TopologicalSpace P] [ChartedSpace H'' P] {k : ℕ} {α : ℝ≥0}

variable (I J M N k α) in
/-- A `C^{k,α}` diffeomorphism: a `C^k` diffeomorphism which is `C^{k,α}` and whose inverse is
`C^{k,α}`. -/
structure HolderDiffeomorph extends M ≃ₘ^k⟮I, J⟯ N where
  /-- The diffeomorphism is `C^{k,α}`. -/
  contMDiffHolder_toFun : ContMDiffHolder I J k α toFun
  /-- The inverse of the diffeomorphism is `C^{k,α}`. -/
  contMDiffHolder_invFun : ContMDiffHolder J I k α invFun

namespace HolderDiffeomorph

/-- The underlying equivalence of a `C^{k,α}` diffeomorphism determines it. -/
theorem toEquiv_injective :
    Function.Injective fun e : HolderDiffeomorph I J M N k α ↦ e.toDiffeomorph.toEquiv
  | ⟨⟨_, _, _⟩, _, _⟩, ⟨⟨_, _, _⟩, _, _⟩, rfl => rfl

instance instEquivLike : EquivLike (HolderDiffeomorph I J M N k α) M N where
  coe e := e.toDiffeomorph
  inv e := e.toDiffeomorph.symm
  left_inv e := e.toDiffeomorph.symm_apply_apply
  right_inv e := e.toDiffeomorph.apply_symm_apply
  coe_injective' _ _ h _ := toEquiv_injective <| DFunLike.ext' h

variable (e : HolderDiffeomorph I J M N k α)

/-- The coercion of the underlying diffeomorphism is the coercion of the `C^{k,α}`
diffeomorphism. -/
@[simp] theorem coe_toDiffeomorph : ⇑e.toDiffeomorph = e := (rfl)

/-- The underlying diffeomorphism determines a `C^{k,α}` diffeomorphism. -/
theorem toDiffeomorph_injective :
    Function.Injective (toDiffeomorph : HolderDiffeomorph I J M N k α → M ≃ₘ^k⟮I, J⟯ N) :=
  fun _ _ h ↦ toEquiv_injective <| congrArg Diffeomorph.toEquiv h

/-- Two `C^{k,α}` diffeomorphisms that agree at every point are equal. -/
@[ext] theorem ext {e e' : HolderDiffeomorph I J M N k α} (h : ∀ x, e x = e' x) : e = e' :=
  DFunLike.ext _ _ h

/-- A `C^{k,α}` diffeomorphism is `C^{k,α}`. -/
theorem contMDiffHolder : ContMDiffHolder I J k α e := e.contMDiffHolder_toFun

/-- A `C^{k,α}` diffeomorphism is `C^k`. -/
theorem contMDiff : ContMDiff I J k e := e.toDiffeomorph.contMDiff

/-- The underlying homeomorphism of a `C^{k,α}` diffeomorphism. -/
def toHomeomorph : M ≃ₜ N := e.toDiffeomorph.toHomeomorph

/-- The coercion of the underlying homeomorphism is the coercion of the `C^{k,α}`
diffeomorphism. -/
@[simp] theorem coe_toHomeomorph : ⇑e.toHomeomorph = e := (rfl)

/-- The homeomorphism of the underlying diffeomorphism is the underlying homeomorphism. -/
@[simp] theorem toDiffeomorph_toHomeomorph : e.toDiffeomorph.toHomeomorph = e.toHomeomorph :=
  (rfl)

/-- The inverse of a `C^{k,α}` diffeomorphism. -/
protected def symm : HolderDiffeomorph J I N M k α where
  toDiffeomorph := e.toDiffeomorph.symm
  contMDiffHolder_toFun := e.contMDiffHolder_invFun
  contMDiffHolder_invFun := e.contMDiffHolder_toFun

/-- The underlying diffeomorphism of the inverse is the inverse diffeomorphism. -/
@[simp] theorem symm_toDiffeomorph : e.symm.toDiffeomorph = e.toDiffeomorph.symm := (rfl)

/-- The coercion of the inverse of the underlying diffeomorphism is the coercion of the
inverse. -/
@[simp] theorem coe_toDiffeomorph_symm : ⇑e.toDiffeomorph.symm = e.symm := (rfl)

/-- The inverse of a `C^{k,α}` diffeomorphism is `C^{k,α}`. -/
theorem contMDiffHolder_symm : ContMDiffHolder J I k α e.symm := e.contMDiffHolder_invFun

/-- The inverse of the inverse is the original `C^{k,α}` diffeomorphism. -/
@[simp] theorem symm_symm : e.symm.symm = e := (rfl)

/-- Applying the inverse after the diffeomorphism gives back the point. -/
@[simp] theorem symm_apply_apply (x : M) : e.symm (e x) = x :=
  e.toDiffeomorph.symm_apply_apply x

/-- Applying the diffeomorphism after its inverse gives back the point. -/
@[simp] theorem apply_symm_apply (y : N) : e (e.symm y) = y :=
  e.toDiffeomorph.apply_symm_apply y

/-- The underlying homeomorphism of the inverse is the inverse homeomorphism. -/
@[simp] theorem symm_toHomeomorph : e.symm.toHomeomorph = e.toHomeomorph.symm := (rfl)

/-- The coercion of the inverse of the underlying homeomorphism is the coercion of the
inverse. -/
@[simp] theorem coe_toHomeomorph_symm : ⇑e.toHomeomorph.symm = e.symm := (rfl)

variable (I M k) in
/-- The identity of `M` as a `C^{k,α}` diffeomorphism, for `α ≤ 1`. -/
protected def refl (hα : α ≤ 1) : HolderDiffeomorph I I M M k α where
  toDiffeomorph := Diffeomorph.refl I M k
  contMDiffHolder_toFun := contMDiffHolder_id hα
  contMDiffHolder_invFun := contMDiffHolder_id hα

/-- The identity `C^{k,α}` diffeomorphism is the identity map. -/
@[simp] theorem coe_refl (hα : α ≤ 1) : ⇑(HolderDiffeomorph.refl I M k hα) = id := (rfl)

/-- The underlying diffeomorphism of the identity is the identity diffeomorphism. -/
@[simp] theorem refl_toDiffeomorph (hα : α ≤ 1) :
    (HolderDiffeomorph.refl I M k hα).toDiffeomorph = Diffeomorph.refl I M k := (rfl)

/-- The inverse of the identity is the identity. -/
@[simp] theorem symm_refl (hα : α ≤ 1) :
    (HolderDiffeomorph.refl I M k hα).symm = HolderDiffeomorph.refl I M k hα := (rfl)

/-- The composite of two `C^{k,α}` diffeomorphisms, for `1 ≤ k` and `α ≤ 1`. -/
protected def trans (hk : 1 ≤ k) (hα : α ≤ 1) (e₁ : HolderDiffeomorph I J M N k α)
    (e₂ : HolderDiffeomorph J K N P k α) : HolderDiffeomorph I K M P k α where
  toDiffeomorph := e₁.toDiffeomorph.trans e₂.toDiffeomorph
  contMDiffHolder_toFun :=
    (e₂.contMDiffHolder.comp hk hα e₁.contMDiffHolder : ContMDiffHolder I K k α (e₂ ∘ e₁))
  contMDiffHolder_invFun :=
    (e₁.contMDiffHolder_symm.comp hk hα e₂.contMDiffHolder_symm :
      ContMDiffHolder K I k α (e₁.symm ∘ e₂.symm))

/-- The composite of two `C^{k,α}` diffeomorphisms is the composite map. -/
@[simp] theorem coe_trans (hk : 1 ≤ k) (hα : α ≤ 1) (e₁ : HolderDiffeomorph I J M N k α)
    (e₂ : HolderDiffeomorph J K N P k α) : ⇑(e₁.trans hk hα e₂) = e₂ ∘ e₁ := (rfl)

/-- The underlying diffeomorphism of a composite is the composite of the underlying
diffeomorphisms. -/
@[simp] theorem trans_toDiffeomorph (hk : 1 ≤ k) (hα : α ≤ 1)
    (e₁ : HolderDiffeomorph I J M N k α) (e₂ : HolderDiffeomorph J K N P k α) :
    (e₁.trans hk hα e₂).toDiffeomorph = e₁.toDiffeomorph.trans e₂.toDiffeomorph := (rfl)

/-- The inverse of a composite is the composite of the inverses in the opposite order. -/
@[simp] theorem symm_trans (hk : 1 ≤ k) (hα : α ≤ 1) (e₁ : HolderDiffeomorph I J M N k α)
    (e₂ : HolderDiffeomorph J K N P k α) :
    (e₁.trans hk hα e₂).symm = e₂.symm.trans hk hα e₁.symm :=
  ext fun _ ↦ rfl

/-- Composing with the identity on the right does nothing. -/
@[simp] theorem trans_refl (hk : 1 ≤ k) (hα : α ≤ 1) :
    e.trans hk hα (HolderDiffeomorph.refl J N k hα) = e :=
  ext fun _ ↦ rfl

/-- Composing with the identity on the left does nothing. -/
@[simp] theorem refl_trans (hk : 1 ≤ k) (hα : α ≤ 1) :
    (HolderDiffeomorph.refl I M k hα).trans hk hα e = e :=
  ext fun _ ↦ rfl

/-- A `C^{k,α}` diffeomorphism followed by its inverse is the identity. -/
@[simp] theorem self_trans_symm (hk : 1 ≤ k) (hα : α ≤ 1) :
    e.trans hk hα e.symm = HolderDiffeomorph.refl I M k hα :=
  ext e.symm_apply_apply

/-- The inverse of a `C^{k,α}` diffeomorphism followed by it is the identity. -/
@[simp] theorem symm_trans_self (hk : 1 ≤ k) (hα : α ≤ 1) :
    e.symm.trans hk hα e = HolderDiffeomorph.refl J N k hα :=
  ext e.apply_symm_apply

/-! ### The group of `C^{k,α}` self-diffeomorphisms -/

section Group

/-- The inverse in the group of `C^{k,α}` self-diffeomorphisms is the inverse `C^{k,α}`
diffeomorphism. -/
instance instInv : Inv (HolderDiffeomorph I I M M k α) where
  inv f := f.symm

/-- The inverse is the inverse `C^{k,α}` diffeomorphism. -/
theorem inv_def (f : HolderDiffeomorph I I M M k α) : f⁻¹ = f.symm := rfl

/-- The inverse in the group is the inverse map. -/
@[simp] theorem coe_inv (f : HolderDiffeomorph I I M M k α) : ⇑(f⁻¹) = f.symm := rfl

/-- The inverse in the group evaluates as the inverse map. -/
@[simp] theorem inv_apply (f : HolderDiffeomorph I I M M k α) (x : M) : f⁻¹ x = f.symm x := rfl

variable [hα : Fact (α ≤ 1)]

/-- The identity `C^{k,α}` diffeomorphism is the unit of the group of `C^{k,α}`
self-diffeomorphisms. -/
instance instOne : One (HolderDiffeomorph I I M M k α) where
  one := HolderDiffeomorph.refl I M k hα.out

/-- The identity element is the identity `C^{k,α}` diffeomorphism. -/
theorem one_def : (1 : HolderDiffeomorph I I M M k α) = HolderDiffeomorph.refl I M k hα.out :=
  rfl

/-- The identity element is the identity map. -/
@[simp] theorem coe_one : ⇑(1 : HolderDiffeomorph I I M M k α) = id := by
  rw [one_def, coe_refl]

/-- The identity element evaluates as the identity map. -/
@[simp] theorem one_apply (x : M) : (1 : HolderDiffeomorph I I M M k α) x = x := by
  rw [coe_one, id_eq]

variable [hk : Fact (1 ≤ k)]

/-- Multiplication of `C^{k,α}` self-diffeomorphisms is composition: `f * g` follows `g` then
`f`, as for `Diffeomorph`. -/
instance instMul : Mul (HolderDiffeomorph I I M M k α) where
  mul f g := g.trans hk.out hα.out f

/-- The product of `C^{k,α}` self-diffeomorphisms is the composite in the opposite order. -/
theorem mul_def (f g : HolderDiffeomorph I I M M k α) : f * g = g.trans hk.out hα.out f := rfl

/-- The product of `C^{k,α}` self-diffeomorphisms is the composite map. -/
@[simp] theorem coe_mul (f g : HolderDiffeomorph I I M M k α) : ⇑(f * g) = f ∘ g := by
  rw [mul_def, coe_trans]

/-- The product of `C^{k,α}` self-diffeomorphisms evaluates as the composite map. -/
@[simp] theorem mul_apply (f g : HolderDiffeomorph I I M M k α) (x : M) : (f * g) x = f (g x) := by
  rw [coe_mul, Function.comp_apply]

/-- For `1 ≤ k` and `α ≤ 1`, the `C^{k,α}` self-diffeomorphisms of `M` form a group, with
`f * g = g.trans f`, identity `refl` and inverse `symm`, as for `Diffeomorph`. -/
instance instGroup : Group (HolderDiffeomorph I I M M k α) where
  mul_assoc _ _ _ := ext fun _ ↦ by simp only [coe_mul, Function.comp_apply]
  one_mul f := f.trans_refl hk.out hα.out
  mul_one f := f.refl_trans hk.out hα.out
  inv_mul_cancel f := f.self_trans_symm hk.out hα.out

end Group

end HolderDiffeomorph

/-! ### Hölder regularity of the inverse -/

/-- **The inverse of a `C^{k,α}` diffeomorphism.** For `1 ≤ k` and `α ≤ 1`, if a `C^k`
diffeomorphism `f` is `C^{k,α}` at `f.symm y`, then its inverse is `C^{k,α}` at `y`. Boundary and
corners are allowed. -/
theorem _root_.Diffeomorph.contMDiffHolderAt_symm (f : M ≃ₘ^k⟮I, J⟯ N) (hk : 1 ≤ k)
    (hα : α ≤ 1) {y : N} (hf : ContMDiffHolderAt I J k α f (f.symm y)) :
    ContMDiffHolderAt J I k α f.symm y :=
  hf.of_local_inverse hk hα (f.symm.contMDiff y) (.of_forall f.symm_apply_apply)
    (.of_forall f.apply_symm_apply)

/-- **The inverse of a `C^{k,α}` diffeomorphism.** For `1 ≤ k` and `α ≤ 1`, the inverse of a `C^k`
diffeomorphism that is `C^{k,α}` is `C^{k,α}`. -/
theorem _root_.Diffeomorph.contMDiffHolder_symm (f : M ≃ₘ^k⟮I, J⟯ N) (hk : 1 ≤ k) (hα : α ≤ 1)
    (hf : ContMDiffHolder I J k α f) : ContMDiffHolder J I k α f.symm :=
  contMDiffHolder_iff.2 fun y ↦ f.contMDiffHolderAt_symm hk hα (contMDiffHolder_iff.1 hf (f.symm y))

/-- A `C^k` diffeomorphism that is `C^{k,α}` is a `C^{k,α}` diffeomorphism, for `1 ≤ k` and
`α ≤ 1`: its inverse is `C^{k,α}` by `Diffeomorph.contMDiffHolder_symm`. -/
def HolderDiffeomorph.ofContMDiffHolder (f : M ≃ₘ^k⟮I, J⟯ N) (hk : 1 ≤ k) (hα : α ≤ 1)
    (hf : ContMDiffHolder I J k α f) : HolderDiffeomorph I J M N k α where
  toDiffeomorph := f
  contMDiffHolder_toFun := hf
  contMDiffHolder_invFun := f.contMDiffHolder_symm hk hα hf

/-- The `C^{k,α}` diffeomorphism built from a `C^{k,α}` diffeomorphism is the same map. -/
@[simp] theorem HolderDiffeomorph.coe_ofContMDiffHolder (f : M ≃ₘ^k⟮I, J⟯ N) (hk : 1 ≤ k)
    (hα : α ≤ 1) (hf : ContMDiffHolder I J k α f) :
    ⇑(HolderDiffeomorph.ofContMDiffHolder f hk hα hf) = f := (rfl)

/-- The underlying diffeomorphism of `HolderDiffeomorph.ofContMDiffHolder f` is `f`. -/
@[simp] theorem HolderDiffeomorph.ofContMDiffHolder_toDiffeomorph (f : M ≃ₘ^k⟮I, J⟯ N)
    (hk : 1 ≤ k) (hα : α ≤ 1) (hf : ContMDiffHolder I J k α f) :
    (HolderDiffeomorph.ofContMDiffHolder f hk hα hf).toDiffeomorph = f := (rfl)

/-- The inverse of `HolderDiffeomorph.ofContMDiffHolder f` is built from the inverse of `f`. -/
@[simp] theorem HolderDiffeomorph.ofContMDiffHolder_symm (f : M ≃ₘ^k⟮I, J⟯ N) (hk : 1 ≤ k)
    (hα : α ≤ 1) (hf : ContMDiffHolder I J k α f) :
    (HolderDiffeomorph.ofContMDiffHolder f hk hα hf).symm =
      HolderDiffeomorph.ofContMDiffHolder f.symm hk hα (f.contMDiffHolder_symm hk hα hf) := (rfl)

/-- A `C^n` diffeomorphism with `k + 1 ≤ n` is a `C^{k,α}` diffeomorphism for every `α ≤ 1`. -/
def _root_.Diffeomorph.toHolderDiffeomorph {n : WithTop ℕ∞} (e : M ≃ₘ^n⟮I, J⟯ N)
    (hn : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ n) (hα : α ≤ 1) : HolderDiffeomorph I J M N k α where
  toEquiv := e.toEquiv
  contMDiff_toFun := e.contMDiff.of_le (le_trans (by simp) hn)
  contMDiff_invFun := e.symm.contMDiff.of_le (le_trans (by simp) hn)
  contMDiffHolder_toFun := (e.contMDiff.of_le hn).contMDiffHolder_one.of_le le_rfl hα (by gcongr)
  contMDiffHolder_invFun :=
    (e.symm.contMDiff.of_le hn).contMDiffHolder_one.of_le le_rfl hα (by gcongr)

/-- The `C^{k,α}` diffeomorphism of a `C^n` diffeomorphism is the same map. -/
@[simp] theorem _root_.Diffeomorph.coe_toHolderDiffeomorph {n : WithTop ℕ∞}
    (e : M ≃ₘ^n⟮I, J⟯ N) (hn : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ n) (hα : α ≤ 1) :
    ⇑(e.toHolderDiffeomorph hn hα) = e := (rfl)

/-- The inverse of the `C^{k,α}` diffeomorphism of a `C^n` diffeomorphism is the
`C^{k,α}` diffeomorphism of its inverse. -/
@[simp] theorem _root_.Diffeomorph.toHolderDiffeomorph_symm {n : WithTop ℕ∞}
    (e : M ≃ₘ^n⟮I, J⟯ N) (hn : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ n) (hα : α ≤ 1) :
    (e.toHolderDiffeomorph hn hα).symm = e.symm.toHolderDiffeomorph hn hα := (rfl)

end TauCeti
