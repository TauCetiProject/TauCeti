/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.Calculus.IteratedFDeriv.LeibnizJet
public import TauCeti.Analysis.Calculus.Jet.HigherOrder
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.ContDiff.Pi
import TauCeti.Analysis.Calculus.IteratedFDeriv.Parametric

/-!
# Spatial derivatives of finite-order differential operators

Let `Q` be a `C^(m + j)` function on an open set of `n`-jets. Write `Q[f]` for the result of
applying `Q` to the `n`-jet of a section `f` of class `C^(n + j)`. The `j`-th derivative of
`Q[f]` is a `C^m` function of the `(n + j)`-jet of `f` wherever its truncation lies in that set.

Fix a compact set of `(n + j)`-jets whose truncations lie in the open domain of `Q`.
Suppose a family `f` is jointly `C^(m + n + j)` at a point and its spatial `(n + j)`-jet
there belongs to this compact set. A common bound on the joint derivatives of orders `1` to `m`
of every entry of this spatial jet gives a uniform bound on the joint derivatives through
order `m` of the `j`-th spatial derivative of `Q[f]` at that point. The latter bound is
independent of the parameter space, family and point.

Public formalization references:
[lean-eval-submissions](https://github.com/frenzymath/lean-eval-submissions) and
[PoincareConjecture](https://github.com/frenzymath/PoincareConjecture).
-/

public section

noncomputable section

namespace TauCeti

open Set Filter
open scoped ContDiff Topology Jet

variable {𝕜 E V W : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- Forgetting the last jet entry is truncation by one order. -/
theorem jetInit_eq_jetTruncate (n : ℕ) (a : (i : Fin (n + 2)) → E [×i]→L[𝕜] V) :
    jetInit 𝕜 E V n a = jetTruncate (Nat.le_succ n) a := by
  funext i
  rw [jetInit_apply, jetTruncate_apply]
  -- `castSucc` and `castLE` keep the same value by definition. The multilinear arity
  -- depends on that value, so rewriting the index alone would change the entry type.
  rfl

variable (𝕜) in
/-- The `j`-th total derivative of a differential operator `Q` of order `n`. It returns only
the order-`j` entry, obtained by differentiating along the shift of the enlarged jet. -/
def jetTotalFDeriv {n : ℕ} (Q : ((i : Fin (n + 1)) → E [×i]→L[𝕜] V) → W) :
    (j : ℕ) → ((i : Fin (n + j + 1)) → E [×i]→L[𝕜] V) → E [×j]→L[𝕜] W
  | 0 => fun a ↦ (continuousMultilinearCurryFin0 𝕜 E W).symm (Q a)
  | j + 1 => fun a ↦ (continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (j + 1) ↦ E) W).symm
      ((fderiv 𝕜 (jetTotalFDeriv Q j) (jetInit 𝕜 E V (n + j) a)).comp
        (jetShift 𝕜 E V (n + j) a))

variable {n j : ℕ} {Q : ((i : Fin (n + 1)) → E [×i]→L[𝕜] V) → W}
  {Ω : Set ((i : Fin (n + 1)) → E [×i]→L[𝕜] V)}

/-- The zeroth total derivative is the operator with values packaged as zero-linear maps. -/
theorem jetTotalFDeriv_zero : jetTotalFDeriv 𝕜 Q 0 =
    fun a ↦ (continuousMultilinearCurryFin0 𝕜 E W).symm (Q a) := by
  rw [jetTotalFDeriv]

/-- The successor equation as a function identity, for rewriting under `fderiv`. -/
theorem jetTotalFDeriv_succ : jetTotalFDeriv 𝕜 Q (j + 1) =
    fun a ↦ (continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (j + 1) ↦ E) W).symm
      ((fderiv 𝕜 (jetTotalFDeriv 𝕜 Q j) (jetInit 𝕜 E V (n + j) a)).comp
        (jetShift 𝕜 E V (n + j) a)) :=
  -- After fixing the tuple, the recursion computes at `n + (j + 1)`, definitionally `n + j + 1`.
  funext fun _ ↦ rfl

/-- At order zero, evaluating the total derivative recovers the original operator. -/
@[simp]
theorem jetTotalFDeriv_zero_apply (a : (i : Fin (n + 1)) → E [×i]→L[𝕜] V) (v : Fin 0 → E) :
    jetTotalFDeriv 𝕜 Q 0 a v = Q a := by
  rw [jetTotalFDeriv_zero, continuousMultilinearCurryFin0_symm_apply_apply]

/-- Currying the first slot differentiates the previous total derivative along the jet shift. -/
@[simp]
theorem curryLeft_jetTotalFDeriv_succ
    (a : (i : Fin (n + j + 2)) → E [×i]→L[𝕜] V) :
    (jetTotalFDeriv 𝕜 Q (j + 1) a).curryLeft =
      (fderiv 𝕜 (jetTotalFDeriv 𝕜 Q j) (jetInit 𝕜 E V (n + j) a)).comp
        (jetShift 𝕜 E V (n + j) a) := by
  rw [jetTotalFDeriv_succ]
  -- The forward map of `continuousMultilinearCurryLeftEquiv` is definitionally `curryLeft`.
  exact (continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (j + 1) ↦ E) W).apply_symm_apply _

/-- The `j`-th total derivative consumes `j` derivatives of `Q` at the truncated jet. -/
theorem _root_.ContDiffAt.jetTotalFDeriv {r m : ℕ∞ω}
    {a : (i : Fin (n + j + 1)) → E [×i]→L[𝕜] V}
    (hQ : ContDiffAt 𝕜 r Q (jetTruncate (Nat.le_add_right n j) a)) (hmj : m + j ≤ r) :
    ContDiffAt 𝕜 m (jetTotalFDeriv 𝕜 Q j) a := by
  induction j generalizing m with
  | zero =>
    rw [jetTruncate_refl] at hQ
    rw [jetTotalFDeriv_zero]
    exact (continuousMultilinearCurryFin0 𝕜 E W).symm.contDiff.comp_contDiffAt a
      (hQ.of_le (by simpa using hmj))
  | succ j ih =>
    rw [Nat.cast_succ, add_comm (j : ℕ∞ω), ← add_assoc] at hmj
    have h := ih (a := jetInit 𝕜 E V (n + j) a) (m := m + 1) (by
      rw [jetInit_eq_jetTruncate, jetTruncate_trans]
      exact hQ) hmj
    rw [jetTotalFDeriv_succ]
    have hd := h.fderiv_right_succ.comp a (jetInit 𝕜 E V (n + j)).contDiff.contDiffAt
    exact (continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (j + 1) ↦ E) W).symm.contDiff
      |>.comp_contDiffAt a (hd.clm_comp (jetShift 𝕜 E V (n + j)).contDiff.contDiffAt)

/-- On an open domain, the total derivative is regular on its full truncation preimage. -/
theorem _root_.ContDiffOn.jetTotalFDeriv {r m : ℕ∞ω} (hQ : ContDiffOn 𝕜 r Q Ω)
    (hΩ : IsOpen Ω) (j : ℕ) (hmj : m + j ≤ r) :
    ContDiffOn 𝕜 m (jetTotalFDeriv 𝕜 Q j) (jetTruncate (Nat.le_add_right n j) ⁻¹' Ω) :=
  fun a ha ↦
    ((hQ.contDiffAt (hΩ.mem_nhds ha)).jetTotalFDeriv (j := j) (a := a) hmj).contDiffWithinAt

/-- The total derivative computes `Dʲ (Q ∘ jetⁿ f)` from the `(n + j)`-jet at a single point. -/
theorem _root_.ContDiffAt.jetTotalFDeriv_iteratedFDeriv {f : E → V} {x : E}
    (hQ : ContDiffAt 𝕜 j Q (fun i ↦ iteratedFDeriv 𝕜 i f x))
    (hf : ContDiffAt 𝕜 (n + j : ℕ) f x) :
    jetTotalFDeriv 𝕜 Q j (fun i ↦ iteratedFDeriv 𝕜 i f x) =
      iteratedFDeriv 𝕜 j (fun y ↦ Q fun i ↦ iteratedFDeriv 𝕜 i f y) x := by
  induction j generalizing x with
  | zero => rw [jetTotalFDeriv_zero, iteratedFDeriv_zero_eq_comp, Function.comp_apply]
  | succ j ih =>
    have hd := hf.hasFDerivAt_iteratedFDeriv_jet (n := n + j)
    have hQj := hQ.of_le (m := j) (by exact_mod_cast Nat.le_succ j)
    have hc : ContinuousAt (fun y (i : Fin (n + 1)) ↦ iteratedFDeriv 𝕜 i f y) x := by
      apply continuousAt_pi.2
      intro i
      exact hf.continuousAt_iteratedFDeriv (by exact_mod_cast (show i.val ≤ n + (j + 1) by omega))
    have heq : (fun y ↦ jetTotalFDeriv 𝕜 Q j (fun i ↦ iteratedFDeriv 𝕜 i f y)) =ᶠ[𝓝 x]
        iteratedFDeriv 𝕜 j (fun y ↦ Q fun i ↦ iteratedFDeriv 𝕜 i f y) := by
      have hnear := hQj.eventually (WithTop.coe_injective.ne (ENat.natCast_ne_top _))
      filter_upwards [hf.eventually (WithTop.coe_injective.ne (ENat.natCast_ne_top _)),
        hc.eventually hnear] with y hy hyQ
      exact ih hyQ (hy.of_le (by exact_mod_cast Nat.le_succ (n + j)))
    have hOp : ContDiffAt 𝕜 1 (jetTotalFDeriv 𝕜 Q j)
        (fun i ↦ iteratedFDeriv 𝕜 i f x) := by
      refine ContDiffAt.jetTotalFDeriv (r := ↑(j + 1 : ℕ)) ?_ ?_
      · rw [jetTruncate_iteratedFDeriv]
        exact hQ
      · rw [Nat.cast_succ, add_comm (1 : ℕ∞ω)]
    have hcomp := (hOp.differentiableAt (by simp)).hasFDerivAt.comp x hd
    rw [jetTotalFDeriv_succ, iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    refine congrArg (continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (j + 1) ↦ E) W).symm ?_
    have hinit := jetInit_fun_coe (n + j) (fun i ↦ iteratedFDeriv 𝕜 i f x)
    let hshift := jetShift 𝕜 E V (n + j) fun i ↦ iteratedFDeriv 𝕜 i f x
    -- `n + (j + 1)` and `n + j + 1` agree by definition, but the tuple type depends on
    -- the order. Transport only the base point by `hinit`, keeping the shift fixed, then
    -- use the chain rule and the local identity for the previous derivative.
    exact (congrArg (fun b ↦ (fderiv 𝕜 (jetTotalFDeriv 𝕜 Q j) b).comp hshift) hinit).trans
      (hcomp.fderiv.symm.trans heq.fderiv_eq)

/-- On a compact range of `(n + j)`-jets, joint derivatives through order `m` of the `j`-th
spatial derivative of the operator are uniformly controlled by joint derivatives through
that same order of the spatial jet entries. The bound is independent of the parameter space,
family and point. -/
theorem _root_.IsCompact.exists_bound_iteratedFDeriv_iteratedFDeriv_comp_jet
    {K : Set ((i : Fin (n + j + 1)) → E [×i]→L[𝕜] V)} (hK : IsCompact K)
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ jetTruncate (Nat.le_add_right n j) ⁻¹' Ω)
    {m : ℕ} (hQ : ContDiffOn 𝕜 (m + j : ℕ) Q Ω) (C : ℝ) :
    ∃ B : ℝ, ∀ {T : Type*} [NormedAddCommGroup T] [NormedSpace 𝕜 T]
      (f : T × E → V) (z : T × E), ContDiffAt 𝕜 (m + n + j : ℕ) f z →
      (fun i : Fin (n + j + 1) ↦ iteratedFDeriv 𝕜 i (fun y ↦ f (z.1, y)) z.2) ∈ K →
      (∀ i : Fin (n + j + 1), ∀ k, 1 ≤ k → k ≤ m →
        ‖iteratedFDeriv 𝕜 k (fun w : T × E ↦
          iteratedFDeriv 𝕜 i (fun y ↦ f (w.1, y)) w.2) z‖ ≤ C) →
      ∀ k ≤ m, ‖iteratedFDeriv 𝕜 k (fun w : T × E ↦ iteratedFDeriv 𝕜 j
        (fun x ↦ Q fun i ↦ iteratedFDeriv 𝕜 i (fun y ↦ f (w.1, y)) x) w.2) z‖ ≤ B := by
  have hopen := hΩ.preimage (contDiff_jetTruncate (hle := Nat.le_add_right n j)
    (n := ∞)).continuous
  obtain ⟨B, hB⟩ := hK.exists_bound_iteratedFDeriv_comp hopen hKΩ
    (hQ.jetTotalFDeriv hΩ j (m := m) (by rw [Nat.cast_add])) (max C 0)
  refine ⟨B, ?_⟩
  intro T _ _ f z hf hz hb k hk
  let J := fun (w : T × E) (i : Fin (n + j + 1)) ↦ iteratedFDeriv 𝕜 i (fun y ↦ f (w.1, y)) w.2
  have hJ (i : Fin (n + j + 1)) : ContDiffAt 𝕜 m (fun w ↦ J w i) z :=
    ContDiffAt.iteratedFDeriv_snd (f := Function.curry f) hf
      (by exact_mod_cast (show m + i.val ≤ m + n + j by omega))
  have hcomp := hB (f := J) hz (contDiffAt_pi.mpr hJ)
    (fun r hr₁ hr ↦ norm_iteratedFDeriv_pi_le (le_max_right _ _)
      (fun i ↦ (hJ i).of_le (by exact_mod_cast hr))
      (fun i ↦ (hb i r hr₁ hr).trans (le_max_left _ _))) k hk
  have heq : (fun w : T × E ↦ iteratedFDeriv 𝕜 j
      (fun x ↦ Q fun i ↦ iteratedFDeriv 𝕜 i (fun y ↦ f (w.1, y)) x) w.2) =ᶠ[𝓝 z]
      jetTotalFDeriv 𝕜 Q j ∘ J := by
    have hs : ContDiffAt 𝕜 (n + j : ℕ) f z :=
      hf.of_le (by exact_mod_cast (show n + j ≤ m + n + j by omega))
    filter_upwards [hs.eventually (WithTop.coe_injective.ne (ENat.natCast_ne_top _)),
      (contDiffAt_pi.mpr hJ).continuousAt.eventually (hopen.mem_nhds (hKΩ hz))] with w hw hwΩ
    dsimp only [J] at hwΩ
    rw [jetTruncate_iteratedFDeriv (𝕜 := 𝕜) (Nat.le_add_right n j)
      (fun y ↦ f (w.1, y)) w.2] at hwΩ
    have hQj := hQ.of_le (m := j) (by exact_mod_cast Nat.le_add_left j m)
    exact ((hQj.contDiffAt (hΩ.mem_nhds hwΩ)).jetTotalFDeriv_iteratedFDeriv
      (j := j) (f := fun y ↦ f (w.1, y))
      (hw.comp w.2 ((contDiffAt_const (c := w.1)).prodMk contDiffAt_id))).symm
  rw [(heq.iteratedFDeriv (𝕜 := 𝕜) k).eq_of_nhds]
  exact hcomp

end TauCeti
