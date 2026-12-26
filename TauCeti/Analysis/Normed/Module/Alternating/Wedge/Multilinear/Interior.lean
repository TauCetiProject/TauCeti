/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Multilinear.Pow
public import TauCeti.Topology.Algebra.Module.Multilinear.Symmetric
import TauCeti.Analysis.Normed.Module.Multilinear.Symmetric
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.RightComm

/-!
# The interior product of `f(φ ∧ ⋯ ∧ φ)`

Let `φ` be an alternating form of even degree with values in `V`, and `f` a symmetric continuous
`(k + 1)`-linear map `V × ⋯ × V → W`. Inserting a vector `x` into the form `f(φ ∧ ⋯ ∧ φ)` of
`ContinuousMultilinearMap.multilinearWedgePow` gives

`ι_x f(φ, …, φ) = (k + 1) f(φ, …, φ, ι_x φ)`.

The right side is the wedge of the form `f(φ, …, φ, ·)`, with values in `V →L[ℝ] W`, and `ι_x φ`
along the evaluation pairing. For the product map `(a₁, …, a_k) ↦ a₁ ⋯ a_k` this is the power rule
`ContinuousAlternatingMap.wedgePow_succ_apply_vecCons`.

## Main results

* `ContinuousMultilinearMap.multilinearWedgePow_succ_apply_vecCons`: the power rule.

## References

* Johan L. Dupont, *Fibre Bundles and Chern–Weil Theory*, Lecture Notes Series 69, Aarhus
  University, 2003, Chapter 9 (characteristic forms `f(F ∧ ⋯ ∧ F)` of a curvature form).
-/

public section

noncomputable section

universe u w

namespace ContinuousMultilinearMap

open ContinuousAlternatingMap

variable {k m : ℕ} {E : Type*} {V : Type u} {W : Type w}
  [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The wedge `f(φ, …, φ, ψ)` of `multilinearWedgePow f.curryRight φ` with a form `ψ`. -/
private abbrev wedgeLast {l : ℕ} (f : V [×(k + 1)]→L[ℝ] W) (φ : E [⋀^Fin m]→L[ℝ] V)
    (ψ : E [⋀^Fin l]→L[ℝ] V) : E [⋀^Fin (m * k + l)]→L[ℝ] W :=
  pairedWedge (k := m * k) (l := l) (.id ℝ (V →L[ℝ] W))
    (ContinuousLinearMap.id ℝ (V →L[ℝ] W)).continuous₂
    (multilinearWedgePow (k := k) f.curryRight φ) ψ

private theorem wedgeLast_self (f : V [×(k + 1)]→L[ℝ] W) (φ : E [⋀^Fin m]→L[ℝ] V) :
    wedgeLast f φ φ = f.multilinearWedgePow φ :=
  (multilinearWedgePow_succ f φ).symm

private theorem multilinearWedgePow_one_apply_vecCons (f : V [×(0 + 1)]→L[ℝ] W)
    (φ : E [⋀^Fin (m + 1)]→L[ℝ] V) (x : E) (v : Fin ((m + 1) * 0 + m) → E) :
    f.multilinearWedgePow φ (Matrix.vecCons x v) =
      wedgeLast f φ (curryLeftTopological (n := m) φ x) v := by
  rw [← wedgeLast_self]
  -- Both sides are wedges with a form of degree `(m + 1) * 0`, which reduces to `0`.
  refine (pairedWedge_apply_zero_left (E := E) (l := m + 1) (.id ℝ (V →L[ℝ] W)) _
    (multilinearWedgePow (k := 0) f.curryRight φ) φ (Matrix.vecCons x v)).trans
    (Eq.trans ?_ (pairedWedge_apply_zero_left (E := E) (l := m) (.id ℝ (V →L[ℝ] W)) _
      (multilinearWedgePow (k := 0) f.curryRight φ) (curryLeftTopological φ x) v).symm)
  rw [curryLeftTopological_apply_apply]
  refine congrArg _ (congrArg φ (funext fun i ↦ ?_))
  induction i using Fin.cases with
  | zero => simp
  | succ i => simp

/-- For symmetric `f`, the form `f(φ, …, φ, ·, ·)` is symmetric in its two open arguments. -/
private theorem multilinearWedgePow_curryRight_curryRight_comm {f : V [×(k + 2)]→L[ℝ] W}
    (hf : f ∈ symmetric ℝ V W (Fin (k + 2))) (φ : E [⋀^Fin m]→L[ℝ] V) (w : Fin (m * k) → E)
    (a b : V) :
    multilinearWedgePow (k := k) f.curryRight.curryRight φ w b a =
      multilinearWedgePow (k := k) f.curryRight.curryRight φ w a b := by
  let L : (V →L[ℝ] V →L[ℝ] W) →L[ℝ] V →L[ℝ] V →L[ℝ] W :=
    (ContinuousLinearMap.flipₗᵢ ℝ V V W).toContinuousLinearEquiv.toContinuousLinearMap
  have hL : L.compContinuousMultilinearMap f.curryRight.curryRight = f.curryRight.curryRight :=
    ContinuousMultilinearMap.ext fun w ↦ ContinuousLinearMap.ext fun a ↦
      ContinuousLinearMap.ext fun b ↦ by
        simpa [L] using curryRight_curryRight_apply_comm hf w b a
  have h := multilinearWedgePow_compContinuousMultilinearMap (W := V →L[ℝ] V →L[ℝ] W)
    (W' := V →L[ℝ] V →L[ℝ] W) L f.curryRight.curryRight φ
  rw [hL] at h
  exact (congrArg (fun η : E [⋀^Fin (m * k)]→L[ℝ] (V →L[ℝ] V →L[ℝ] W) ↦ η w a b) h).symm

/-- `ContinuousAlternatingMap.pairedWedge_pairedWedge_right_comm` for normed coefficient spaces and
an even product of degrees. The instances of the coefficient spaces come from their norms, as in
`ContinuousMultilinearMap.multilinearWedgePow_succ`. -/
private theorem pairedWedge_pairedWedge_right_comm_of_even {F₁ F₂ F₃ F₁₂ F₁₃ G : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] [NormedAddCommGroup F₁₂] [NormedSpace ℝ F₁₂]
    [NormedAddCommGroup F₁₃] [NormedSpace ℝ F₁₃] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {n a b : ℕ} (hab : Even (a * b)) (mu₁₂ : F₁ →L[ℝ] F₂ →L[ℝ] F₁₂) (mu : F₁₂ →L[ℝ] F₃ →L[ℝ] G)
    (mu₁₃ : F₁ →L[ℝ] F₃ →L[ℝ] F₁₃) (nu : F₁₃ →L[ℝ] F₂ →L[ℝ] G)
    (h : ∀ x y z, nu (mu₁₃ x z) y = mu (mu₁₂ x y) z)
    (φ : E [⋀^Fin n]→L[ℝ] F₁) (ψ : E [⋀^Fin a]→L[ℝ] F₂) (χ : E [⋀^Fin b]→L[ℝ] F₃)
    (v : Fin (n + a + b) → E) :
    pairedWedge mu mu.continuous₂ (pairedWedge mu₁₂ mu₁₂.continuous₂ φ ψ) χ v =
      pairedWedge nu nu.continuous₂ (pairedWedge mu₁₃ mu₁₃.continuous₂ φ χ) ψ
        (v ∘ Fin.cast (Nat.add_right_comm n b a)) := by
  rw [pairedWedge_pairedWedge_right_comm mu₁₂ mu mu₁₃ nu _ _ mu₁₃.continuous₂ nu.continuous₂ h,
    hab.neg_one_pow, one_smul]

/-- `f(φ, …, φ, ψ, φ) = f(φ, …, φ, φ, ψ)` for symmetric `f` and `φ` of even degree. -/
private theorem pairedWedge_wedgeLast_curryRight {l : ℕ} {f : V [×(k + 2)]→L[ℝ] W}
    (hf : f ∈ symmetric ℝ V W (Fin (k + 2))) (hm : Even m) (φ : E [⋀^Fin m]→L[ℝ] V)
    (ψ : E [⋀^Fin l]→L[ℝ] V) (v : Fin (m * k + l + m) → E) :
    pairedWedge (k := m * k + l) (l := m) (.id ℝ (V →L[ℝ] W))
        (ContinuousLinearMap.id ℝ (V →L[ℝ] W)).continuous₂ (wedgeLast f.curryRight φ ψ) φ v =
      wedgeLast (k := k + 1) f φ ψ (v ∘ Fin.cast (Nat.add_right_comm (m * k) m l)) := by
  let L : (V →L[ℝ] V →L[ℝ] W) →L[ℝ] V →L[ℝ] V →L[ℝ] W :=
    (ContinuousLinearMap.flipₗᵢ ℝ V V W).toContinuousLinearEquiv.toContinuousLinearMap
  have h := pairedWedge_pairedWedge_right_comm_of_even (n := m * k) (a := l) (b := m)
    (hm.mul_left l) (ContinuousLinearMap.id ℝ (V →L[ℝ] V →L[ℝ] W))
    (ContinuousLinearMap.id ℝ (V →L[ℝ] W)) L (ContinuousLinearMap.id ℝ (V →L[ℝ] W))
    (fun _ _ _ ↦ by simp [L]) (multilinearWedgePow (k := k) f.curryRight.curryRight φ) ψ φ v
  refine h.trans (congrArg (fun η : E [⋀^Fin (m * k + m)]→L[ℝ] (V →L[ℝ] W) ↦
    pairedWedge (k := m * k + m) (l := l) (ContinuousLinearMap.id ℝ (V →L[ℝ] W))
      (ContinuousLinearMap.id ℝ (V →L[ℝ] W)).continuous₂ η ψ
      (v ∘ Fin.cast (Nat.add_right_comm (m * k) m l))) ?_)
  refine Eq.trans ?_ (multilinearWedgePow_succ f.curryRight φ).symm
  ext w y
  rw [pairedWedge_apply, pairedWedge_apply]
  refine congrArg (fun T : V →L[ℝ] W ↦ T y) (congrArg _ (Finset.sum_congr rfl fun σ _ ↦ ?_))
  exact congrArg _ (ContinuousLinearMap.ext fun z ↦
    multilinearWedgePow_curryRight_curryRight_comm hf φ _ _ z)

private theorem multilinearWedgePow_succ_apply_vecCons_step {f : V [×(k + 2)]→L[ℝ] W}
    (hf : f ∈ symmetric ℝ V W (Fin (k + 2))) (hm : Even (m + 1)) (φ : E [⋀^Fin (m + 1)]→L[ℝ] V)
    (x : E)
    (ih : curryLeftTopological (n := (m + 1) * k + m)
      (multilinearWedgePow (k := k + 1) f.curryRight φ) x =
        ((k : ℝ) + 1) • wedgeLast f.curryRight φ (curryLeftTopological (n := m) φ x))
    (v : Fin ((m + 1) * (k + 1) + m) → E) :
    f.multilinearWedgePow φ (Matrix.vecCons x v) =
      (((k + 1 : ℕ) : ℝ) + 1) •
        wedgeLast (k := k + 1) f φ (curryLeftTopological (n := m) φ x) v := by
  have hsign : (-1 : ℝ) ^ ((m + 1) * k + m + 1) = 1 :=
    Even.neg_one_pow (by rw [add_assoc]; exact (hm.mul_right k).add hm)
  have h := curryLeftTopological_pairedWedge (k := (m + 1) * k + m) (l := m)
    (.id ℝ (V →L[ℝ] W)) (ContinuousLinearMap.id ℝ (V →L[ℝ] W)).continuous₂
    (multilinearWedgePow (k := k + 1) f.curryRight φ) φ x v
  rw [ih, pairedWedge_smul_left, _root_.smul_apply,
    pairedWedge_wedgeLast_curryRight hf hm, hsign, one_smul] at h
  rw [← wedgeLast_self, Nat.cast_succ, add_smul ((k : ℝ) + 1) 1, one_smul]
  exact (curryLeftTopological_apply_apply _ _ _).symm.trans h

/-- The power rule for coefficients `W` in a universe closed under `V →L[ℝ] ·`, so that the
induction may pass from `W` to `V →L[ℝ] W`. -/
private theorem multilinearWedgePow_succ_apply_vecCons_aux (hm : Even (m + 1))
    (φ : E [⋀^Fin (m + 1)]→L[ℝ] V) (x : E) (k : ℕ) :
    ∀ {W : Type (max u w)} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : V [×(k + 1)]→L[ℝ] W},
      f ∈ symmetric ℝ V W (Fin (k + 1)) → ∀ v : Fin ((m + 1) * k + m) → E,
        f.multilinearWedgePow φ (Matrix.vecCons x v) =
          ((k : ℝ) + 1) • wedgeLast f φ (curryLeftTopological (n := m) φ x) v := by
  induction k with
  | zero =>
    intro W _ _ f _ v
    have h0 : ((0 : ℕ) : ℝ) + 1 = 1 := by norm_num
    rw [h0, one_smul]
    exact multilinearWedgePow_one_apply_vecCons f φ x v
  | succ k ih =>
    intro W _ _ f hf v
    exact multilinearWedgePow_succ_apply_vecCons_step hf hm φ x
      (ContinuousAlternatingMap.ext fun w ↦ (curryLeftTopological_apply_apply _ _ _).trans
        (ih (curryRight_mem_symmetric hf) w)) v

/-- **The power rule for `f(φ ∧ ⋯ ∧ φ)`.** For a symmetric continuous `(k + 1)`-linear map `f` and a
form `φ` of even degree, inserting a vector `x` gives
`ι_x f(φ, …, φ) = (k + 1) f(φ, …, φ, ι_x φ)`. -/
theorem multilinearWedgePow_succ_apply_vecCons {f : V [×(k + 1)]→L[ℝ] W}
    (hf : f ∈ symmetric ℝ V W (Fin (k + 1))) (hm : Even (m + 1)) (φ : E [⋀^Fin (m + 1)]→L[ℝ] V)
    (x : E) (v : Fin ((m + 1) * k + m) → E) :
    f.multilinearWedgePow φ (Matrix.vecCons x v) =
      ((k : ℝ) + 1) • pairedWedge (.id ℝ (V →L[ℝ] W))
        (ContinuousLinearMap.id ℝ (V →L[ℝ] W)).continuous₂
        (multilinearWedgePow (k := k) f.curryRight φ) (curryLeftTopological (n := m) φ x) v := by
  let e : W →L[ℝ] ULift.{u} W :=
    (ContinuousLinearEquiv.ulift : ULift.{u} W ≃L[ℝ] W).symm.toContinuousLinearMap
  let L : (V →L[ℝ] W) →L[ℝ] V →L[ℝ] ULift.{u} W := ContinuousLinearMap.compL ℝ V W (ULift.{u} W) e
  have hL : (e.compContinuousMultilinearMap f).curryRight =
      L.compContinuousMultilinearMap f.curryRight :=
    ContinuousMultilinearMap.ext fun w ↦ ContinuousLinearMap.ext fun a ↦ by
      simp [L]
  have h := multilinearWedgePow_succ_apply_vecCons_aux.{u, w} hm φ x k
    (f := e.compContinuousMultilinearMap f)
    (mem_symmetric.2 fun w σ ↦ congrArg e (mem_symmetric.1 hf w σ)) v
  have hw := compContinuousAlternatingMap_pairedWedge (.id ℝ (V →L[ℝ] W))
    (ContinuousLinearMap.id ℝ (V →L[ℝ] W)).continuous₂ (.id ℝ (V →L[ℝ] ULift.{u} W))
    (ContinuousLinearMap.id ℝ (V →L[ℝ] ULift.{u} W)).continuous₂ L (.id ℝ V) e
    (fun _ _ ↦ by simp [L])
    (multilinearWedgePow (k := k) f.curryRight φ) (curryLeftTopological (n := m) φ x)
  rw [wedgeLast, hL, multilinearWedgePow_compContinuousMultilinearMap,
    multilinearWedgePow_compContinuousMultilinearMap] at h
  -- `e` is `ULift.up`, so applying `ULift.down` to both sides gives the statement by definition.
  exact congrArg ULift.down
    (h.trans (congrArg (((k : ℝ) + 1) • ·) (DFunLike.congr_fun hw v).symm))

end ContinuousMultilinearMap
