/-
Copyright (c) 2026 Mischa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mischa
-/
module

public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.TotallySplit
public import TauCeti.NumericalAnalysis.Symplectic.Physics.Classical.Lagrangian

/-! # Hamiltonian Mechanics

Formalizes the Legendre-Fenchel transform, proves finite-dimensional involutivity under
convexity and supercoercivity, and equates Hamilton and Euler-Lagrange flows.

## Implementation Notes

Textbooks write H = p*qdot - L by silently inverting p = dL/dqdot, whereas
legendreTransform_involutive requires convexity and supercoercivity.
-/

@[expose] public section

namespace PhysProof

/-- Defines `legendreTransform` (legendre Transform) in Hamiltonian Mechanics. -/
noncomputable def legendreTransform {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (f : V → ℝ) : V → ℝ :=
  fun y => ⨆ x : V, (inner (𝕜 := ℝ) y x - f x)

/-- Defines `IsSupercoercive` (Is Supercoercive) in Hamiltonian Mechanics. -/
def IsSupercoercive {V : Type*} [NormedAddCommGroup V] (f : V → ℝ) : Prop :=
  ∀ C : ℝ, ∃ R : ℝ, ∀ x : V, R ≤ ‖x‖ → C * ‖x‖ ≤ f x

private theorem legendreTransform_bddAbove {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (f : V → ℝ)
    (hconv : ConvexOn ℝ Set.univ f) (_hlsc : LowerSemicontinuous f)
    (hsc : IsSupercoercive f) (z : V) :
    BddAbove (Set.range (fun x => @inner ℝ V _ z x - f x)) := by
  obtain ⟨R₀, hR⟩ := hsc (‖z‖ + 1)
  set R := max R₀ 1
  have hf_cont : Continuous f := hconv.locallyLipschitz.continuous
  have hg_cont : Continuous (fun x => @inner ℝ V _ z x - f x) :=
    (continuous_const.inner continuous_id).sub hf_cont
  have hball_compact : IsCompact (Metric.closedBall (0 : V) R) :=
    isCompact_closedBall 0 R
  obtain ⟨M, hM⟩ := hball_compact.exists_isMaxOn (Metric.nonempty_closedBall.mpr
    (by positivity : (0 : ℝ) ≤ R)) hg_cont.continuousOn
  use max ((fun x => @inner ℝ V _ z x - f x) M) 0
  rintro _ ⟨x, rfl⟩
  by_cases hx : ‖x‖ ≤ R
  · have hx_mem : x ∈ Metric.closedBall (0 : V) R := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    exact le_max_left _ _ |>.trans' (hM.2 hx_mem)
  · push Not at hx
    have hx_ge : R₀ ≤ ‖x‖ := le_of_max_le_left hx.le
    have h1 : @inner ℝ V _ z x ≤ ‖z‖ * ‖x‖ := real_inner_le_norm z x
    have h2 : (‖z‖ + 1) * ‖x‖ ≤ f x := hR x hx_ge
    have h3 : @inner ℝ V _ z x - f x ≤ 0 := by nlinarith [norm_nonneg x]
    exact le_max_right _ _ |>.trans' h3

private theorem exists_subgradient {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (f : V → ℝ)
    (hconv : ConvexOn ℝ Set.univ f) (_hlsc : LowerSemicontinuous f) (y : V) :
    ∃ p : V, ∀ x : V, f x ≥ f y + @inner ℝ V _ p (x - y) := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have hf_cont : Continuous f := hconv.locallyLipschitz.continuous
  set S := {q : V × ℝ | f q.1 < q.2}
  have hS_open : IsOpen S := isOpen_lt hf_cont.fst' continuous_snd
  have hS_convex : Convex ℝ S := by
    have h := hconv.convex_strict_epigraph
    convert h using 1
    ext ⟨v, t⟩
    simp [S, Set.mem_univ]
  have hpoint : (y, f y) ∉ S := by simp [S]
  obtain ⟨φ, hφ⟩ := geometric_hahn_banach_open_point hS_convex hS_open hpoint
  set α : V →L[ℝ] ℝ := φ.comp (ContinuousLinearMap.inl ℝ V ℝ)
  set β : ℝ := φ (0, 1)
  have hφ_decomp : ∀ (v : V) (t : ℝ), φ (v, t) = α v + β * t := by
    intro v t
    have h1 : (v, t) = (v, (0 : ℝ)) + ((0 : V), t) := by ext <;> simp
    have h2 : ((0 : V), t) = t • ((0 : V), (1 : ℝ)) := by ext <;> simp
    calc φ (v, t) = φ ((v, 0) + ((0 : V), t)) := by rw [← h1]
      _ = φ (v, 0) + φ ((0 : V), t) := map_add φ _ _
      _ = α v + φ ((0 : V), t) := by rfl
      _ = α v + φ (t • ((0 : V), (1 : ℝ))) := by rw [h2]
      _ = α v + t * φ ((0 : V), (1 : ℝ)) := by rw [map_smul, smul_eq_mul]
      _ = α v + β * t := by ring
  have hβ_nonpos : β ≤ 0 := by
    by_contra hβ_pos
    push Not at hβ_pos
    have hmem : (y, f y + 1) ∈ S := by
      simp only [S, Set.mem_ofPred_eq]; linarith
    have hsep := hφ (y, f y + 1) hmem
    rw [hφ_decomp, hφ_decomp] at hsep
    linarith
  have hβ_ne_zero : β ≠ 0 := by
    intro hβ_eq
    have hmem : (y, f y + 1) ∈ S := by
      simp only [S, Set.mem_ofPred_eq]; linarith
    have hsep := hφ (y, f y + 1) hmem
    rw [hφ_decomp, hφ_decomp, hβ_eq] at hsep
    linarith
  have hβ_neg : β < 0 := lt_of_le_of_ne hβ_nonpos hβ_ne_zero
  have h_main : ∀ w : V, α w + β * f w ≤ α y + β * f y := by
    intro w
    by_contra h
    push Not at h
    set gap := α w + β * f w - (α y + β * f y)
    have hgap_pos : 0 < gap := by linarith
    set ε := gap / (2 * (-β)) with hε_def
    have hε_pos : 0 < ε := div_pos hgap_pos (mul_pos two_pos (neg_pos.mpr hβ_neg))
    have hmem : (w, f w + ε) ∈ S := by
      simp only [S, Set.mem_ofPred_eq]; linarith
    have hsep := hφ (w, f w + ε) hmem
    rw [hφ_decomp, hφ_decomp] at hsep
    have hβε : β * ε = -(gap / 2) := by
      rw [hε_def]; field_simp
    linarith
  have h_subgrad : ∀ w : V, f w ≥ f y + (-β)⁻¹ * (α w - α y) := by
    intro w
    have hw := h_main w
    have h1 : α w - α y ≤ -β * (f w - f y) := by nlinarith
    have hnβ_pos : (0 : ℝ) < -β := neg_pos.mpr hβ_neg
    rw [ge_iff_le, ← sub_nonneg]
    have h2 : (-β)⁻¹ * (α w - α y) ≤ f w - f y := by
      rw [inv_mul_le_iff₀ hnβ_pos]
      linarith [h1]
    linarith
  set p := (InnerProductSpace.toDual ℝ V).symm ((-β)⁻¹ • α) with hp_def
  use p
  intro x
  specialize h_subgrad x
  rw [ge_iff_le] at h_subgrad ⊢
  calc f y + @inner ℝ V _ p (x - y)
      = f y + (InnerProductSpace.toDual ℝ V p) (x - y) := by
        rw [InnerProductSpace.toDual_apply_apply]
      _ = f y + ((-β)⁻¹ • α) (x - y) := by
        congr 1; rw [hp_def]; simp [LinearIsometryEquiv.apply_symm_apply]
      _ = f y + (-β)⁻¹ * α (x - y) := by
        simp [_root_.smul_apply]
      _ = f y + (-β)⁻¹ * (α x - α y) := by
        congr 1; rw [map_sub]
      _ ≤ f x := h_subgrad

/-- Establishes `legendreTransform_involutive` (legendre Transform involutive) in Hamiltonian
Mechanics. -/
theorem legendreTransform_involutive {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (f : V → ℝ)
    (hconv : ConvexOn ℝ Set.univ f) (hlsc : LowerSemicontinuous f)
    (hsc : IsSupercoercive f) :
    legendreTransform (legendreTransform f) = f := by
  funext y
  simp only [legendreTransform]
  apply le_antisymm
  · apply ciSup_le
    intro z
    have hbdd : BddAbove (Set.range (fun x => @inner ℝ V _ z x - f x)) :=
      legendreTransform_bddAbove f hconv hlsc hsc z
    have h : @inner ℝ V _ z y - f y ≤ ⨆ x, (@inner ℝ V _ z x - f x) :=
      le_ciSup hbdd y
    linarith [real_inner_comm y z]
  · obtain ⟨p, hp⟩ := exists_subgradient f hconv hlsc y
    have hbdd_outer : BddAbove
        (Set.range (fun z => @inner ℝ V _ y z - ⨆ x, (@inner ℝ V _ z x - f x))) := by
      use f y
      rintro _ ⟨z, rfl⟩
      have hbdd_z : BddAbove (Set.range (fun x => @inner ℝ V _ z x - f x)) :=
        legendreTransform_bddAbove f hconv hlsc hsc z
      have h : @inner ℝ V _ z y - f y ≤ ⨆ x, (@inner ℝ V _ z x - f x) :=
        le_ciSup hbdd_z y
      linarith [real_inner_comm y z]
    apply le_ciSup_of_le hbdd_outer p
    have hbdd_p : BddAbove (Set.range (fun x => @inner ℝ V _ p x - f x)) := by
      use @inner ℝ V _ p y - f y
      rintro _ ⟨x, rfl⟩
      linarith [hp x, inner_sub_right (𝕜 := ℝ) p x y]
    have hsup_eq : ⨆ x, (@inner ℝ V _ p x - f x) = @inner ℝ V _ p y - f y := by
      apply le_antisymm
      · apply ciSup_le
        intro x
        have := hp x
        have : @inner ℝ V _ p x - f x ≤ @inner ℝ V _ p y - f y := by
          linarith [inner_sub_right (𝕜 := ℝ) p x y]
        exact this
      · exact le_ciSup hbdd_p y
    rw [hsup_eq]
    linarith [real_inner_comm y p]

/-- Defines `HamiltonianFn` (Hamiltonian Fn) in Hamiltonian Mechanics. -/
abbrev HamiltonianFn (Q : Type*) [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] :=
  Q × Q × ℝ → ℝ

/-- Defines `lagrangianToHamiltonian` (lagrangian To Hamiltonian) in Hamiltonian Mechanics. -/
noncomputable def lagrangianToHamiltonian {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (L : AutonomousLagrangian Q) :
    Q × Q → ℝ :=
  fun ⟨q, p⟩ => legendreTransform (L.toFun q) p

/-- Defines `isHamiltonFlow` (is Hamilton Flow) in Hamiltonian Mechanics. -/
def isHamiltonFlow {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (H : Q × Q → ℝ) (q p : ℝ → Q) : Prop :=
  ∀ t : ℝ,
    (∀ v : Q, inner (𝕜 := ℝ) (deriv q t) v =
      fderiv ℝ (fun p' => H (q t, p')) (p t) v) ∧
    (∀ v : Q, inner (𝕜 := ℝ) (deriv p t) v =
      -(fderiv ℝ (fun q' => H (q', p t)) (q t) v))

private lemma hamilton_envelope_p {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (L : AutonomousLagrangian Q) (q p : ℝ → Q)
    (hbdd : ∀ (q₀ p₀ : Q),
      BddAbove (Set.range (fun v => @inner ℝ Q _ p₀ v - L.toFun q₀ v)))
    (hsup_attain : ∀ t : ℝ, ∀ v : Q,
      @inner ℝ Q _ (p t) v - L.toFun (q t) v ≤
        @inner ℝ Q _ (p t) (deriv q t) - L.toFun (q t) (deriv q t))
    (hH_p_diff : ∀ (q₀ p₀ : Q),
      DifferentiableAt ℝ (fun p' => lagrangianToHamiltonian L (q₀, p')) p₀)
    (t : ℝ) (w : Q) :
    fderiv ℝ (fun p' => lagrangianToHamiltonian L (q t, p')) (p t) w =
      inner (𝕜 := ℝ) (deriv q t) w := by
  set H := lagrangianToHamiltonian L with hH_def
  set v₀ := deriv q t
  set qt := q t
  set pt := p t
  set Lqt := L.toFun qt
  set D := fun p' => H (qt, p') - @inner ℝ Q _ p' v₀ + Lqt v₀
  have hD_nonneg : ∀ p' : Q, 0 ≤ D p' := by
    intro p'
    simp only [D, hH_def, lagrangianToHamiltonian, legendreTransform]
    linarith [le_ciSup (hbdd qt p') v₀]
  have hD_zero : D pt = 0 := by
    simp only [D, hH_def, lagrangianToHamiltonian, legendreTransform]
    have h_le : ⨆ v, (@inner ℝ Q _ pt v - Lqt v) ≤ @inner ℝ Q _ pt v₀ - Lqt v₀ :=
      ciSup_le (hsup_attain t)
    have h_ge : @inner ℝ Q _ pt v₀ - Lqt v₀ ≤ ⨆ v, (@inner ℝ Q _ pt v - Lqt v) :=
      le_ciSup (hbdd qt pt) v₀
    linarith
  have h_inner_eq : (fun p' => @inner ℝ Q _ p' v₀) = ⇑(innerSL ℝ v₀) := by
    ext p'; simp only [innerSL_apply_apply]; exact (real_inner_comm p' v₀).symm
  have hD_min : IsLocalMin D pt := by
    change ∀ᶠ x in nhds pt, D pt ≤ D x
    apply Filter.Eventually.of_forall
    intro x
    rw [hD_zero]
    exact hD_nonneg x
  have hD_fderiv_zero : fderiv ℝ D pt = 0 := hD_min.fderiv_eq_zero
  have hH_fderiv : fderiv ℝ (fun p' => H (qt, p')) pt = innerSL ℝ v₀ := by
    have hD_hasFDeriv : HasFDerivAt D
        (fderiv ℝ (fun p' => H (qt, p')) pt - innerSL ℝ v₀) pt := by
      have h1 : HasFDerivAt (fun p' => H (qt, p'))
          (fderiv ℝ (fun p' => H (qt, p')) pt) pt :=
        (hH_p_diff qt pt).hasFDerivAt
      have h2 : HasFDerivAt (fun p' => @inner ℝ Q _ p' v₀) (innerSL ℝ v₀) pt := by
        rw [h_inner_eq]
        exact (innerSL ℝ v₀).hasFDerivAt
      have h3 : HasFDerivAt (fun (_ : Q) => Lqt v₀) (0 : Q →L[ℝ] ℝ) pt :=
        hasFDerivAt_const (Lqt v₀) pt
      have h_all : HasFDerivAt (fun p' => H (qt, p') - @inner ℝ Q _ p' v₀ + Lqt v₀)
          (fderiv ℝ (fun p' => H (qt, p')) pt - innerSL ℝ v₀ + 0) pt :=
        (h1.sub h2).add h3
      simp only [add_zero] at h_all
      exact h_all
    rw [hD_hasFDeriv.fderiv] at hD_fderiv_zero
    exact sub_eq_zero.mp hD_fderiv_zero
  have h := congr_fun (congr_arg DFunLike.coe hH_fderiv) w
  rw [h]
  exact innerSL_apply_apply (𝕜 := ℝ) v₀ w

/-- Establishes `hamilton_eulerLagrange_equiv` (hamilton euler Lagrange equiv) in Hamiltonian
Mechanics. -/
theorem hamilton_eulerLagrange_equiv {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] [CompleteSpace Q] (L : AutonomousLagrangian Q)
    (_hconv : ∀ q : Q, StrictConvexOn ℝ Set.univ (L.toFun q))
    (q : ℝ → Q) (p : ℝ → Q)
    (hbdd : ∀ (q₀ p₀ : Q),
      BddAbove (Set.range (fun v => @inner ℝ Q _ p₀ v - L.toFun q₀ v)))
    (hsup_attain : ∀ t : ℝ, ∀ v : Q,
      @inner ℝ Q _ (p t) v - L.toFun (q t) v ≤
        @inner ℝ Q _ (p t) (deriv q t) - L.toFun (q t) (deriv q t))
    (hL_q_diff : ∀ (v₀ q₀ : Q), DifferentiableAt ℝ (fun q' => L.toFun q' v₀) q₀)
    (hH_q_diff : ∀ (p₀ q₀ : Q),
      DifferentiableAt ℝ (fun q' => lagrangianToHamiltonian L (q', p₀)) q₀)
    (hH_p_diff : ∀ (q₀ p₀ : Q),
      DifferentiableAt ℝ (fun p' => lagrangianToHamiltonian L (q₀, p')) p₀) :
    (∀ t : ℝ, ∀ w : Q, inner (𝕜 := ℝ) (p t) w = fderiv ℝ (L.toFun (q t)) (deriv q t) w) →
    ((∀ t : ℝ,
      deriv (fun s => fderiv ℝ (L.toFun (q s)) (deriv q s)) t =
        fderiv ℝ (fun x => L.toFun x (deriv q t)) (q t)) ↔
    isHamiltonFlow (lagrangianToHamiltonian L) q p) := by
  set H := lagrangianToHamiltonian L with hH_def
  intro hp_conj
  have envelope_p : ∀ t : ℝ, ∀ w : Q,
      fderiv ℝ (fun p' => H (q t, p')) (p t) w =
        inner (𝕜 := ℝ) (deriv q t) w :=
    hamilton_envelope_p L q p hbdd hsup_attain hH_p_diff
  have envelope_q : ∀ t : ℝ, ∀ w : Q,
      fderiv ℝ (fun q' => H (q', p t)) (q t) w =
        -(fderiv ℝ (fun q' => L.toFun q' (deriv q t)) (q t) w) := by
    intro t w
    set v₀ := deriv q t
    set qt := q t
    set pt := p t
    set D := fun q' => H (q', pt) + L.toFun q' v₀ - @inner ℝ Q _ pt v₀
    have hD_nonneg : ∀ q' : Q, 0 ≤ D q' := by
      intro q'
      simp only [D, hH_def, lagrangianToHamiltonian, legendreTransform]
      linarith [le_ciSup (hbdd q' pt) v₀]
    have hD_zero : D qt = 0 := by
      simp only [D, hH_def, lagrangianToHamiltonian, legendreTransform]
      have h_le : ⨆ v, (@inner ℝ Q _ pt v - L.toFun qt v) ≤
          @inner ℝ Q _ pt v₀ - L.toFun qt v₀ :=
        ciSup_le (hsup_attain t)
      have h_ge : @inner ℝ Q _ pt v₀ - L.toFun qt v₀ ≤
          ⨆ v, (@inner ℝ Q _ pt v - L.toFun qt v) :=
        le_ciSup (hbdd qt pt) v₀
      linarith
    have hD_min : IsLocalMin D qt := by
      change ∀ᶠ x in nhds qt, D qt ≤ D x
      apply Filter.Eventually.of_forall
      intro x
      rw [hD_zero]
      exact hD_nonneg x
    have hD_fderiv_zero : fderiv ℝ D qt = 0 := hD_min.fderiv_eq_zero
    have hL_part_diff : DifferentiableAt ℝ (fun q' => L.toFun q' v₀) qt :=
      hL_q_diff v₀ qt
    have hH_part_diff : DifferentiableAt ℝ (fun q' => H (q', pt)) qt :=
      hH_q_diff pt qt
    have hD_hasFDeriv : HasFDerivAt D
        (fderiv ℝ (fun q' => H (q', pt)) qt + fderiv ℝ (fun q' => L.toFun q' v₀) qt) qt := by
      have h1 : HasFDerivAt (fun q' => H (q', pt))
          (fderiv ℝ (fun q' => H (q', pt)) qt) qt := hH_part_diff.hasFDerivAt
      have h2 : HasFDerivAt (fun q' => L.toFun q' v₀)
          (fderiv ℝ (fun q' => L.toFun q' v₀) qt) qt := hL_part_diff.hasFDerivAt
      have h3 : HasFDerivAt (fun (_ : Q) => @inner ℝ Q _ pt v₀) (0 : Q →L[ℝ] ℝ) qt :=
        hasFDerivAt_const _ qt
      have h_add : HasFDerivAt (fun q' => H (q', pt) + L.toFun q' v₀)
          (fderiv ℝ (fun q' => H (q', pt)) qt + fderiv ℝ (fun q' => L.toFun q' v₀) qt) qt :=
        h1.add h2
      have h_all : HasFDerivAt (fun q' => H (q', pt) + L.toFun q' v₀ - @inner ℝ Q _ pt v₀)
          (fderiv ℝ (fun q' => H (q', pt)) qt + fderiv ℝ (fun q' => L.toFun q' v₀) qt - 0) qt :=
        h_add.sub h3
      simp only [sub_zero] at h_all
      exact h_all
    have hfderiv_eq : fderiv ℝ D qt =
        fderiv ℝ (fun q' => H (q', pt)) qt + fderiv ℝ (fun q' => L.toFun q' v₀) qt :=
      hD_hasFDeriv.fderiv
    rw [hfderiv_eq] at hD_fderiv_zero
    have h0 := congr_fun (congr_arg DFunLike.coe hD_fderiv_zero) w
    simp only [_root_.add_apply, _root_.zero_apply] at h0
    linarith
  have p_deriv_bridge : ∀ t : ℝ, ∀ w : Q,
      inner (𝕜 := ℝ) (deriv p t) w =
        (deriv (fun s => fderiv ℝ (L.toFun (q s)) (deriv q s)) t) w := by
    intro t' w'
    set F := (fun s => fderiv ℝ (L.toFun (q s)) (deriv q s))
    have hF_inner : ∀ s, F s = innerSL ℝ (p s) := by
      intro s
      exact (ContinuousLinearMap.ext (hp_conj s)).symm
    rw [show @inner ℝ Q _ (deriv p t') w' =
        (innerSL ℝ (deriv p t')) w' from rfl]
    conv_rhs =>
      rw [show F = (fun s => innerSL ℝ (p s)) from funext hF_inner]
    congr 1
    by_cases hp_diff : DifferentiableAt ℝ p t'
    · exact ((innerSL ℝ).hasFDerivAt.comp_hasDerivAt t'
        hp_diff.hasDerivAt).deriv.symm
    · rw [deriv_zero_of_not_differentiableAt hp_diff, map_zero]
      symm; apply deriv_zero_of_not_differentiableAt
      intro h_abs
      apply hp_diff
      set τ := InnerProductSpace.toDual ℝ Q
      have hp_factor :
          p = (fun s => τ.symm (innerSL ℝ (p s))) := by
        funext s
        change p s = τ.symm (τ (p s))
        simp
      rw [hp_factor]
      let cle := τ.symm.toContinuousLinearEquiv
      exact cle.differentiableAt.comp t' h_abs
  constructor
  · intro hEL t
    constructor
    · intro w
      exact (envelope_p t w).symm
    · intro w
      have hbridge := p_deriv_bridge t w
      have hEL_t := hEL t
      have hEL_w : (deriv (fun s => fderiv ℝ (L.toFun (q s)) (deriv q s)) t) w =
          (fderiv ℝ (fun x => L.toFun x (deriv q t)) (q t)) w :=
        congr_fun (congr_arg DFunLike.coe hEL_t) w
      have henv := envelope_q t w
      rw [hbridge, hEL_w]
      linarith
  · intro hHam t
    obtain ⟨_, hHam2⟩ := hHam t
    ext w
    have henv := envelope_q t w
    have hham2w := hHam2 w
    have hbridge := p_deriv_bridge t w
    linarith

/-- Defines `canonicalSymplecticForm` (canonical Symplectic Form) in Hamiltonian Mechanics. -/
def canonicalSymplecticForm {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] :
    Q × Q → Q × Q → ℝ :=
  fun ⟨dq₁, dp₁⟩ ⟨dq₂, dp₂⟩ =>
    inner (𝕜 := ℝ) dp₁ dq₂ - inner (𝕜 := ℝ) dp₂ dq₁

/-- Establishes `canonicalSymplecticForm_nondegenerate` (canonical Symplectic Form
nondegenerate) in Hamiltonian Mechanics. -/
theorem canonicalSymplecticForm_nondegenerate {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] :
    ∀ (u : Q × Q),
      (∀ v : Q × Q, canonicalSymplecticForm (Q := Q) u v = 0) → u = 0 := by
  rintro ⟨dq, dp⟩ h
  simp only [canonicalSymplecticForm] at h
  have hdq : dq = 0 := by
    have h1 := h (0, dq)
    simp only [inner_zero_right, zero_sub] at h1
    rw [neg_eq_zero] at h1
    exact (inner_self_eq_zero (𝕜 := ℝ)).mp h1
  have hdp : dp = 0 := by
    have h2 := h (dp, 0)
    simp only [inner_zero_left, sub_zero] at h2
    exact (inner_self_eq_zero (𝕜 := ℝ)).mp h2
  exact Prod.ext hdq hdp

/-- Establishes `hamiltonian_energy_conservation` (hamiltonian energy conservation) in
Hamiltonian Mechanics. -/
theorem hamiltonian_energy_conservation {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (H : Q × Q → ℝ) (hH : ContDiff ℝ 1 (fun x : Q × Q => H x))
    (q p : ℝ → Q) (hflow : isHamiltonFlow H q p)
    (hq : Differentiable ℝ q) (hp : Differentiable ℝ p) :
    ∀ t : ℝ, HasDerivAt (fun s => H (q s, p s)) 0 t := by
  intro t
  have hHdiff : Differentiable ℝ H := hH.differentiable one_ne_zero
  have hH_at : HasFDerivAt H (fderiv ℝ H (q t, p t)) (q t, p t) :=
    hHdiff.differentiableAt.hasFDerivAt
  have hqp_deriv : HasDerivAt (fun s => (q s, p s)) (deriv q t, deriv p t) t :=
    hq.differentiableAt.hasDerivAt.prodMk hp.differentiableAt.hasDerivAt
  have hchain : HasDerivAt (fun s => H (q s, p s))
      ((fderiv ℝ H (q t, p t)) (deriv q t, deriv p t)) t := by
    have := hH_at.comp_hasDerivAt t hqp_deriv
    simpa only [Function.comp_def] using this
  suffices h : (fderiv ℝ H (q t, p t)) (deriv q t, deriv p t) = 0 by rwa [h] at hchain
  have hlin : (fderiv ℝ H (q t, p t)) (deriv q t, deriv p t) =
      (fderiv ℝ H (q t, p t)) (deriv q t, 0) +
      (fderiv ℝ H (q t, p t)) (0, deriv p t) := by
    rw [← (fderiv ℝ H (q t, p t)).map_add]; congr 1; ext <;> simp
  have hpartial_q : ∀ v : Q, (fderiv ℝ H (q t, p t)) (v, 0) =
      fderiv ℝ (fun q' => H (q', p t)) (q t) v := by
    intro v
    have hinl : HasFDerivAt (fun q' => ((q' : Q), p t))
        ((ContinuousLinearMap.id ℝ Q).prod (0 : Q →L[ℝ] Q)) (q t) :=
      (hasFDerivAt_id (q t)).prodMk (hasFDerivAt_const (p t) (q t))
    have hcomp : fderiv ℝ (H ∘ (fun q' => (q', p t))) (q t) =
        (fderiv ℝ H (q t, p t)).comp
        ((ContinuousLinearMap.id ℝ Q).prod (0 : Q →L[ℝ] Q)) := by
      rw [fderiv_comp (q t) hHdiff.differentiableAt hinl.differentiableAt, hinl.fderiv]
    rw [show (fun q' => H (q', p t)) = H ∘ (fun q' => (q', p t)) from rfl, hcomp]
    simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
  have hpartial_p : ∀ v : Q, (fderiv ℝ H (q t, p t)) (0, v) =
      fderiv ℝ (fun p' => H (q t, p')) (p t) v := by
    intro v
    have hinr : HasFDerivAt (fun p' => ((q t : Q), (p' : Q)))
        ((0 : Q →L[ℝ] Q).prod (ContinuousLinearMap.id ℝ Q)) (p t) :=
      (hasFDerivAt_const (q t) (p t)).prodMk (hasFDerivAt_id (p t))
    have hcomp : fderiv ℝ (H ∘ (fun p' => (q t, p'))) (p t) =
        (fderiv ℝ H (q t, p t)).comp
        ((0 : Q →L[ℝ] Q).prod (ContinuousLinearMap.id ℝ Q)) := by
      rw [fderiv_comp (p t) hHdiff.differentiableAt hinr.differentiableAt, hinr.fderiv]
    rw [show (fun p' => H (q t, p')) = H ∘ (fun p' => (q t, p')) from rfl, hcomp]
    simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
  obtain ⟨hq_eq, hp_eq⟩ := hflow t
  have hp_val : fderiv ℝ (fun p' => H (q t, p')) (p t) (deriv p t) =
      inner (𝕜 := ℝ) (deriv q t) (deriv p t) := (hq_eq (deriv p t)).symm
  have hq_val : fderiv ℝ (fun q' => H (q', p t)) (q t) (deriv q t) =
      -(inner (𝕜 := ℝ) (deriv p t) (deriv q t)) := by linarith [hp_eq (deriv q t)]
  rw [hlin, hpartial_q, hpartial_p, hq_val, hp_val,
      real_inner_comm (deriv p t) (deriv q t)]
  ring

end PhysProof

namespace PhysProof
end PhysProof

end
