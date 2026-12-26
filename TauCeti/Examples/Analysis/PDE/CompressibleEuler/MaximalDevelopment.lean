/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.Development.Common
public import TauCeti.Examples.Analysis.PDE.CompressibleEuler.Development
import TauCeti.Analysis.PDE.CompressibleEuler.CausalCurve.CausalPast
import TauCeti.Analysis.PDE.CompressibleEuler.Development.OfSolution
import TauCeti.Examples.Analysis.PDE.CompressibleEuler.DomainOfDependence

/-!
# Checks for maximal developments of data for the compressible Euler equations

* **Maximal developments need not be unique.** In one space dimension, for the pressure law
  `P = ρ²`, take the data `ρ = 1/2`, `v = 2` on `x < -1` and `ρ = 1/2`, `v = -2` on `x > 1`. The
  sound speed is `1`, and the two constant states have the domains of dependence `x < -1 + t` and
  `x > 1 - t`. These overlap after the time `1`. One can continue either of the two states and stop
  the other one at the time `1`. This gives two developments which take different values at the
  point `(2, 0)`, so they are not compatible, and there are two different maximal developments. The
  maximal common development is the part of the intersection of the two domains before the time `1`.
* **Constant data on a ball.** In space dimension `n ≥ 1`, for constant data of sound speed `c₀` and
  velocity `v₀` on the ball `B(x₀, R)`, the constant solution on
  `{t ≥ t₀, |x - x₀ - (t - t₀) v₀| < R - c₀ (t - t₀)}` is the largest development.
-/

public section

open Set Metric

namespace TauCeti.CompressibleEuler.Examples

/-! ### Two colliding streams -/

section Collision

/-- The equation of state with the pressure `P = ρ²`. -/
noncomputable def squareLaw : EquationOfState :=
  (BarotropicEquationOfState.polytropic 1 2 one_pos two_pos).toEquationOfState

/-- The state of density `1/2` and velocity `-2 σ`. For `σ = 1` and `σ = -1` this is a stream which
moves towards the origin from the side of `σ`. -/
noncomputable def stream (σ : ℝ) : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ :=
  (1 / 2, EuclideanSpace.single 0 (-2 * σ), 0)

/-- The region `{t ≥ 0, σ x > 1 - t}`. For `σ = 1` and `σ = -1` it consists of the points which
depend on the data on the side of `σ`. -/
def tower (σ : ℝ) : Set (ℝ × EuclideanSpace ℝ (Fin 1)) := {q | 0 ≤ q.1 ∧ 1 - q.1 < σ * q.2 0}

/-- The data of the two streams, on `|x| > 1`. -/
noncomputable def collisionData (x : EuclideanSpace ℝ (Fin 1)) :
    ℝ × EuclideanSpace ℝ (Fin 1) × ℝ := if 0 < x 0 then stream 1 else stream (-1)

/-- The region in which the stream from the side of `σ` is continued for all times, and the other
one up to the time `1`. -/
def collisionDomain (σ : ℝ) : Set (ℝ × EuclideanSpace ℝ (Fin 1)) :=
  tower σ ∪ tower (-σ) ∩ {q | q.1 < 1}

open Classical in
/-- The field which is the stream from the side of `σ` in the region of this stream, and the other
stream elsewhere. -/
noncomputable def collisionField (σ : ℝ) (q : ℝ × EuclideanSpace ℝ (Fin 1)) :
    ℝ × EuclideanSpace ℝ (Fin 1) × ℝ := if q ∈ tower σ then stream σ else stream (-σ)

variable {σ : ℝ}

/-- The states of the law `P = ρ²` are those of positive density. -/
@[simp]
theorem mem_domain_squareLaw {z : ℝ × ℝ} : z ∈ squareLaw.domain ↔ 0 < z.1 := by
  simp [squareLaw]

/-- The pressure is `ρ²` at positive densities. -/
theorem pressure_squareLaw {z : ℝ × ℝ} (hz : 0 < z.1) : squareLaw.pressure z = z.1 ^ 2 := by
  simp [squareLaw, hz]

/-- The density of a stream is `1/2`. -/
@[simp]
theorem stream_fst (σ : ℝ) : (stream σ).1 = 1 / 2 := (rfl)

/-- The velocity of the stream from the side of `σ` is `-2 σ`. -/
@[simp]
theorem stream_snd_fst (σ : ℝ) : (stream σ).2.1 = EuclideanSpace.single 0 (-2 * σ) := (rfl)

/-- The entropy of a stream is `0`. -/
@[simp]
theorem stream_snd_snd (σ : ℝ) : (stream σ).2.2 = 0 := (rfl)

/-- The points which depend on the data on the side of `σ`. -/
@[simp]
theorem mem_tower {q : ℝ × EuclideanSpace ℝ (Fin 1)} :
    q ∈ tower σ ↔ 0 ≤ q.1 ∧ 1 - q.1 < σ * q.2 0 := Iff.rfl

/-- On the side `x > 0` the data are those of the stream from this side. -/
theorem collisionData_of_pos {x : EuclideanSpace ℝ (Fin 1)} (hx : 0 < x 0) :
    collisionData x = stream 1 := ite_eq_left hx

/-- On the side `x ≤ 0` the data are those of the stream from the side `x < 0`. -/
theorem collisionData_of_nonpos {x : EuclideanSpace ℝ (Fin 1)} (hx : x 0 ≤ 0) :
    collisionData x = stream (-1) := ite_eq_right hx.not_gt

/-- The points of the region of the stream from the side of `σ`, and those of the region of the
other stream before the time `1`. -/
@[simp]
theorem mem_collisionDomain {q : ℝ × EuclideanSpace ℝ (Fin 1)} :
    q ∈ collisionDomain σ ↔ q ∈ tower σ ∨ q ∈ tower (-σ) ∧ q.1 < 1 := Iff.rfl

/-- In the region of the stream from the side of `σ` the field is this stream. -/
theorem collisionField_of_mem {q : ℝ × EuclideanSpace ℝ (Fin 1)} (hq : q ∈ tower σ) :
    collisionField σ q = stream σ := ite_eq_left hq

/-- Outside the region of the stream from the side of `σ` the field is the other stream. -/
theorem collisionField_of_notMem {q : ℝ × EuclideanSpace ℝ (Fin 1)} (hq : q ∉ tower σ) :
    collisionField σ q = stream (-σ) := ite_eq_right hq

private theorem stream_mem_domain (σ : ℝ) :
    ((stream σ).1, (stream σ).2.2) ∈ squareLaw.domain := by
  simp

/-- The streams have sound speed `1` and velocity `-2 σ`. -/
theorem acousticalCone_stream (σ : ℝ) :
    squareLaw.acousticalCone (fun _ : ℝ × EuclideanSpace ℝ (Fin 1) ↦ stream σ) =
      fun _ ↦ (1, EuclideanSpace.single 0 (-2 * σ)) := by
  have hc : (BarotropicEquationOfState.polytropic 1 2 one_pos two_pos).soundSpeed (1 / 2) = 1 := by
    have h := BarotropicEquationOfState.soundSpeed_polytropic_sq one_pos two_pos
      (one_half_pos (α := ℝ))
    refine (sq_eq_sq₀ (BarotropicEquationOfState.soundSpeed_pos _ (by simp)).le zero_le_one).1 ?_
    rw [h]
    norm_num
  rw [EquationOfState.acousticalCone_const]
  simp only [stream, squareLaw, BarotropicEquationOfState.soundSpeed_toEquationOfState, hc]

/-- The constant stream from the side of `σ = ±1` is a development of its data on `σ x > 1` over the
region `{t ≥ 0, σ x > 1 - t}`. -/
theorem isDevelopment_stream (hσ : σ = 1 ∨ σ = -1) :
    squareLaw.IsDevelopment 0 ⊥ {x | 1 < σ * x 0} (fun _ ↦ stream σ) (tower σ)
      (fun _ ↦ stream σ) := by
  have hD : IsHalfSpaceDomain 0 (tower σ) :=
    isHalfSpaceDomain_setOf_lt (by fun_prop) (by fun_prop) 0
  have hslice : tower σ ∩ {0} ×ˢ univ = {0} ×ˢ {x | 1 < σ * x 0} := by
    ext ⟨t, x⟩
    simp only [tower, mem_inter_iff, mem_ofPred_eq, mem_prod, mem_singleton_iff, mem_univ, and_true]
    constructor
    · rintro ⟨⟨-, h⟩, rfl⟩
      simpa using h
    · rintro ⟨rfl, h⟩
      simpa using h
  refine ⟨hD, by simp +contextual, hslice, EquationOfState.isSolution_const hD.uniqueDiffOn _
    (stream_mem_domain σ), by simp, by simp, ?_⟩
  rw [acousticalCone_stream]
  refine futureDomainOfDependence_subset.antisymm fun p hp ↦ ?_
  -- Past causal curves from `p` move away from the origin with speed at least `1`.
  have hclosed : IsClosed {q : ℝ × EuclideanSpace ℝ (Fin 1) | 0 ≤ q.1 ∧
      σ * p.2 0 + (p.1 - q.1) ≤ σ * q.2 0} := by
    rw [ofPred_and]
    exact (isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))
  refine mem_futureDomainOfDependence_of_isComplete hD continuousOn_const (fun _ _ ↦ one_pos) hp
    hclosed.isComplete (fun q hq ↦ ⟨hq.1, ?_⟩) (fun _ _ ↦ le_rfl)
    (fun J x hx t ht ↦ ⟨(hx.mem t ht).1, ?_⟩) hslice.subset
  · linarith [hq.2, hp.2]
  · have h := (PiLp.norm_apply_le _ 0).trans
      (hx.norm_sub_sub_smul_le_add (M := 1)
        (v₀ := EuclideanSpace.single 0 (-2 * σ)) (by simp) ht p.2 p.1)
    simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, ite_true, smul_eq_mul, sub_self,
      zero_smul, norm_zero, zero_add, one_mul, Real.norm_eq_abs, abs_le] at h
    rcases hσ with rfl | rfl <;> linarith [h.1, h.2]

/-- Before the time `1` the two regions do not meet. -/
private theorem notMem_tower {q : ℝ × EuclideanSpace ℝ (Fin 1)} (hq : q ∈ tower (-σ))
    (hq₁ : q.1 < 1) : q ∉ tower σ := fun h ↦ by
  linarith [h.2, hq.2]

private theorem collisionData_eq (hσ : σ = 1 ∨ σ = -1) {x : EuclideanSpace ℝ (Fin 1)}
    (hx : 1 < σ * x 0) : collisionData x = stream σ := by
  rcases hσ with rfl | rfl
  · exact collisionData_of_pos (by linarith)
  · exact collisionData_of_nonpos (by linarith)

/-- **One stream wins.** The two streams on `|x| > 1` have a development in which the stream from
the side of `σ = ±1` is continued for all times, and the other one up to the time `1`. -/
theorem isDevelopment_collision (hσ : σ = 1 ∨ σ = -1) :
    squareLaw.IsDevelopment 0 ⊥ {x | 1 < |x 0|} collisionData (collisionDomain σ)
      (collisionField σ) := by
  have hσ' : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> simp
  have h₁ : squareLaw.IsDevelopment 0 ⊥ {x | 1 < σ * x 0} collisionData (tower σ)
      (collisionField σ) :=
    ((isDevelopment_stream hσ).congr fun _ hq ↦ collisionField_of_mem hq).congr_data
      fun _ hx ↦ collisionData_eq hσ hx
  have h₂ : squareLaw.IsDevelopment 0 ⊥ {x | 1 < -σ * x 0} collisionData
      (tower (-σ) ∩ {q | q.1 < 1}) (collisionField σ) :=
    (((isDevelopment_stream hσ').inter_fst_lt one_pos).congr fun _ hq ↦
      collisionField_of_notMem (notMem_tower hq.1 hq.2)).congr_data
        fun _ hx ↦ collisionData_eq hσ' hx
  have h := EquationOfState.IsDevelopment.iUnion (e := squareLaw) (t₀ := 0) (Λ := ⊥)
    (Ubar := collisionData) (U := collisionField σ)
    (S := fun b : Bool ↦ cond b {x | 1 < σ * x 0} {x | 1 < -σ * x 0})
    (D := fun b : Bool ↦ cond b (tower σ) (tower (-σ) ∩ {q | q.1 < 1}))
    (by rintro (_ | _) <;> assumption)
  rw [← union_eq_iUnion, ← union_eq_iUnion] at h
  have hS : {x : EuclideanSpace ℝ (Fin 1) | 1 < |x 0|} =
      {x | 1 < σ * x 0} ∪ {x | 1 < -σ * x 0} := by
    ext x
    simp only [mem_ofPred_eq, mem_union, lt_abs]
    rcases hσ with rfl | rfl
    · simp
    · simp [or_comm]
  rwa [hS, collisionDomain]

/-- The two developments are not compatible: they differ at the point `(2, 0)`. -/
theorem not_eqOn_collision : ¬ EqOn (collisionField 1) (collisionField (-1))
    (collisionDomain 1 ∩ collisionDomain (-1)) := by
  have hmem (σ : ℝ) : ((2 : ℝ), (0 : EuclideanSpace ℝ (Fin 1))) ∈ tower σ := by
    simp only [tower, mem_ofPred_eq, PiLp.zero_apply]
    norm_num
  intro h
  have h₀ := h ⟨.inl (hmem 1), .inl (hmem (-1))⟩
  rw [collisionField_of_mem (hmem 1), collisionField_of_mem (hmem (-1))] at h₀
  have h₁ := congrArg (fun U ↦ U.2.1 0) h₀
  norm_num at h₁

/-- Before the time `1` the two developments have the same domain. -/
private theorem collisionDomain_inter_fst_lt (σ : ℝ) :
    collisionDomain σ ∩ {q | q.1 < 1} = (tower σ ∪ tower (-σ)) ∩ {q | q.1 < 1} := by
  rw [collisionDomain, union_inter_distrib_right, inter_assoc, inter_self,
    ← union_inter_distrib_right]

/-- **The maximal common development of the two developments** consists of the points of the
intersection of their domains before the time `1`: the slice of the intersection at the time `1` is
empty, and the causal past of a later point crosses it. -/
theorem maximalCommonDevelopment_collision :
    {p ∈ collisionDomain 1 | causalPast (squareLaw.acousticalCone (collisionField 1))
      (collisionDomain 1) p ⊆ collisionDomain (-1)} =
      collisionDomain 1 ∩ collisionDomain (-1) ∩ {q | q.1 < 1} := by
  have h₁ := isDevelopment_collision (σ := 1) (.inl rfl)
  have h₂ := isDevelopment_collision (σ := -1) (.inr rfl)
  have hdom : collisionDomain 1 ∩ {q | q.1 < 1} = collisionDomain (-1) ∩ {q | q.1 < 1} := by
    rw [collisionDomain_inter_fst_lt, collisionDomain_inter_fst_lt, neg_neg, union_comm]
  ext p
  constructor
  · rintro ⟨hp, hpast⟩
    refine ⟨⟨hp, hpast (self_mem_causalPast.2 hp)⟩, ?_⟩
    by_contra hp₁
    obtain ⟨q, hq, hq₁⟩ := exists_mem_causalPast_fst_eq (prod_mono_right (subset_univ _))
      (h₁.mem_futureDomainOfDependence hp) ⟨zero_le_one, not_lt.1 hp₁⟩
    -- At the time `1` the first domain lies in `x > 0` and the second one in `x < 0`.
    have hq₂ := (causalPast_subset hq).resolve_right fun h ↦ h.2.ne hq₁
    have hq₃ := (hpast hq).resolve_right fun h ↦ h.2.ne hq₁
    linarith [hq₂.2, hq₃.2]
  · rintro ⟨⟨hp, -⟩, hp₁⟩
    have h := h₁.inter_fst_lt one_pos
    exact (EquationOfState.maximalCommonDevelopment h₁ h₂).2.2.2 _ _ h inter_subset_left
      (hdom.subset.trans inter_subset_left) ⟨hp, hp₁⟩

/-- **Maximal developments need not be unique.** The data of the two streams have two different
maximal developments. They are not compatible. -/
theorem exists_isMax_not_compatible : ∃ m₁ m₂ : squareLaw.Development 0 ⊥
    {x : EuclideanSpace ℝ (Fin 1) | 1 < |x 0|} collisionData,
      IsMax m₁ ∧ IsMax m₂ ∧ m₁ ≠ m₂ ∧ ¬ m₁.Compatible m₂ := by
  obtain ⟨m₁, h₁, hm₁⟩ := EquationOfState.exists_maximal_development
    (isDevelopment_collision (.inl rfl)).toDevelopment
  obtain ⟨m₂, h₂, hm₂⟩ := EquationOfState.exists_maximal_development
    (isDevelopment_collision (.inr rfl)).toDevelopment
  have hnot : ¬ m₁.Compatible m₂ := fun h ↦ not_eqOn_collision
    ((EquationOfState.Development.compatible_toDevelopment_iff _ _).1 (h.mono h₁ h₂))
  exact ⟨m₁, m₂, hm₁, hm₂, fun h ↦ hnot (h ▸ .refl _), hnot⟩

end Collision

/-! ### Constant data on a ball -/

/-- For a constant cone field `(c₀, v₀)` with `c₀ > 0` on the half-space `[t₀, ∞) × E`, the domain
of dependence of the ball `{t₀} × B(x₀, R)` lies in the backward cone over the ball. -/
private theorem futureDomainOfDependence_const_ball_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] {c₀ : ℝ} (hc₀ : 0 < c₀) (v₀ x₀ : E)
    (t₀ R : ℝ) :
    futureDomainOfDependence (fun _ ↦ (c₀, v₀)) (Ici t₀ ×ˢ univ) ({t₀} ×ˢ ball x₀ R) ⊆
      {q | t₀ ≤ q.1 ∧ ‖q.2 - x₀ - (q.1 - t₀) • v₀‖ < R - c₀ * (q.1 - t₀)} := by
  intro p hp
  have hp₀ : t₀ ≤ p.1 := (futureDomainOfDependence_subset hp).1
  refine ⟨hp₀, ?_⟩
  -- Translate the initial time to `0`, and restrict to a slab which ends after the point.
  have hq : p - (t₀, 0) ∈ futureDomainOfDependence (fun _ ↦ (c₀, v₀))
      (Ici 0 ×ˢ univ) ({0} ×ˢ ball x₀ R) := by
    have h := futureDomainOfDependence_comp_smul_add (κ := fun _ : ℝ × E ↦ (c₀, v₀))
      (D := Ici t₀ ×ˢ univ) (S := {t₀} ×ˢ ball x₀ R) one_pos (t₀, 0)
    have hD : (fun q : ℝ × E ↦ (1 : ℝ) • q + (t₀, 0)) ⁻¹' (Ici t₀ ×ˢ univ) = Ici 0 ×ˢ univ := by
      ext; simp
    have hS : (fun q : ℝ × E ↦ (1 : ℝ) • q + (t₀, 0)) ⁻¹' ({t₀} ×ˢ ball x₀ R) =
        {0} ×ˢ ball x₀ R := by
      ext; simp
    rw [hD, hS] at h
    simpa [h] using hp
  have hslab := futureDomainOfDependence_inter_subset (D' := Ico 0 (p.1 - t₀ + 1) ×ˢ univ)
    (prod_mono_left Ico_subset_Ici_self)
    (fun q hq r hr ↦ ⟨⟨(causalPast_subset hr).1, (fst_le_of_mem_causalPast hr).trans_lt hq.1.2⟩,
      mem_univ _⟩) ⟨hq, ⟨sub_nonneg.2 hp₀, lt_add_one _⟩, mem_univ _⟩
  have hS : ({0} : Set ℝ) ×ˢ ball x₀ R ⊆ Ico 0 (p.1 - t₀ + 1) ×ˢ univ :=
    prod_mono (singleton_subset_iff.2 ⟨le_rfl, by linarith⟩) (subset_univ _)
  rw [inter_eq_left.2 hS, futureDomainOfDependence_const_ball hc₀] at hslab
  simpa [sub_right_comm] using hslab.2

/-- **Constant data on a ball have a largest development.** In space dimension `n ≥ 1`, every
development of the constant data `(ρ₀, v₀, s₀)`, of sound speed `c₀`, on the ball `B(x₀, R)` lies
below the constant solution on `{t ≥ t₀, |x - x₀ - (t - t₀) v₀| < R - c₀ (t - t₀)}`. -/
theorem isTop_const_ball {n : ℕ} [NeZero n] {e : EquationOfState} {ρ s : ℝ}
    (hz : (ρ, s) ∈ e.domain) (v₀ x₀ : EuclideanSpace ℝ (Fin n)) (t₀ R : ℝ) :
    IsTop (isDevelopment_const_ball hz v₀ x₀ t₀ R).toDevelopment := by
  have hU := EquationOfState.isSolution_const (e := e)
    (isHalfSpaceDomain_Ici_prod_univ (E := EuclideanSpace ℝ (Fin n)) t₀).uniqueDiffOn v₀ hz
  obtain ⟨-, hmax⟩ := EquationOfState.isGreatest_development_of_solution (Λ := ⊥)
    (S := ball x₀ R) (Ubar := fun _ ↦ (ρ, v₀, s)) hU isOpen_ball (by simp) (by simp) (by simp)
  intro d
  obtain ⟨hsub, -⟩ := hmax d.domain d.field d.isDevelopment
  rw [EquationOfState.Development.le_iff_domain_subset,
    EquationOfState.IsDevelopment.domain_toDevelopment]
  rw [e.acousticalCone_const] at hsub
  exact hsub.trans (futureDomainOfDependence_const_ball_subset (e.soundSpeed_pos hz) v₀ x₀ t₀ R)

end TauCeti.CompressibleEuler.Examples
