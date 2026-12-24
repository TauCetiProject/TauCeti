/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
import TauCeti.LinearAlgebra.Submodule.DirectedUnion

/-!
# Eigenclasses and coefficients of a filtered module

Suppose an endomorphism acts by a scalar on each graded piece of a descending filtration.
A class at degree `s` lifts to an eigenvector modulo any deeper term if the differences
between its eigenvalue and the intervening eigenvalues are units. The lift is unique
modulo that term. Extract a coefficient by reducing modulo the image of the shifted operator
and the next filtration step. For an exhaustive filtration the maps on individual steps
glue to a global coefficient map. No basis, field or finite generation hypothesis is needed.
-/

public section

namespace Module.End

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable {F : ℤ → Submodule R M} {T : Module.End R M} {μ : ℤ → R} {a b : ℤ}

/-- If an operator acts by units on the graded pieces from `a` through `b - 1`,
an element of `F a` whose image lies in `F b` already belongs to `F b`. -/
theorem mem_of_apply_mem_of_isUnit (hF : Antitone F) (hab : a ≤ b)
    (hT : ∀ i ∈ Set.Ico a b, ∀ x ∈ F i, T x - μ i • x ∈ F (i + 1))
    (hu : ∀ i ∈ Set.Ico a b, IsUnit (μ i)) {x : M}
    (hx : x ∈ F a) (hy : T x ∈ F b) : x ∈ F b := by
  suffices ∀ i, a ≤ i → i ≤ b → x ∈ F i from this b hab le_rfl
  intro i
  induction i using Int.inductionOn' (b := a) with
  | zero => exact fun _ _ ↦ hx
  | pred i hi _ => intro h; omega
  | succ i hi ih =>
    intro _ hj
    have hm : i ∈ Set.Ico a b := ⟨hi, by omega⟩
    apply ((F (i + 1)).smul_mem_iff_of_isUnit (hu i hm)).mp
    simpa only [sub_sub_cancel] using (F (i + 1)).sub_mem (hF hj hy)
      (hT i hm x (ih hi (by omega)))

/-- An endomorphism acting by units on the graded pieces is surjective modulo the
last term of the interval. -/
theorem exists_sub_apply_mem_of_isUnit (hF : Antitone F) (hab : a ≤ b)
    (hT : ∀ i ∈ Set.Ico a b, ∀ x ∈ F i, T x - μ i • x ∈ F (i + 1))
    (hu : ∀ i ∈ Set.Ico a b, IsUnit (μ i)) {x : M} (hx : x ∈ F a) :
    ∃ y ∈ F a, x - T y ∈ F b := by
  induction b using Int.inductionOn' (b := a) with
  | zero => exact ⟨0, zero_mem _, by simpa⟩
  | pred i hi _ => omega
  | succ i hi ih =>
    have hs : Set.Ico a i ⊆ Set.Ico a (i + 1) := Set.Ico_subset_Ico_right (by omega)
    obtain ⟨y, hy, hd⟩ := ih hi (fun j hj ↦ hT j (hs hj)) (fun j hj ↦ hu j (hs hj))
    let d := x - T y
    have hm : i ∈ Set.Ico a (i + 1) := ⟨hi, by omega⟩
    obtain ⟨u, hunit⟩ := hu i hm
    let r : R := ↑u⁻¹
    have hr : r * μ i = 1 := by rw [← hunit]; exact u.inv_mul
    refine ⟨y + r • d, (F a).add_mem hy (hF hi ((F i).smul_mem r hd)), ?_⟩
    rw [map_add, map_smul, ← sub_sub]
    simpa only [smul_sub, smul_smul, hr, one_smul, neg_sub] using
      (F (i + 1)).neg_mem ((F (i + 1)).smul_mem r (hT i hm d hd))

private theorem sub_scalar_on_graded (c : R)
    (hT : ∀ i ∈ Set.Ico a b, ∀ x ∈ F i, T x - μ i • x ∈ F (i + 1)) :
    ∀ i ∈ Set.Ico a b, ∀ x ∈ F i, (T - c • 1) x - (μ i - c) • x ∈ F (i + 1) := by
  intro i hi z hz
  rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, sub_smul,
    sub_sub_sub_cancel_right]
  exact hT i hi z hz

/-- Correct an approximate eigenvector with error in `F a` to precision `F b`, preserving
its class modulo `F a`. Only the eigenvalue differences on this interval matter. -/
theorem exists_sub_mem_and_sub_smul_mem (hF : Antitone F) (hab : a ≤ b)
    (hT : ∀ i ∈ Set.Ico a b, ∀ x ∈ F i, T x - μ i • x ∈ F (i + 1))
    {c : R} (hu : ∀ i ∈ Set.Ico a b, IsUnit (μ i - c))
    {x : M} (hx : T x - c • x ∈ F a) :
    ∃ y, y - x ∈ F a ∧ T y - c • y ∈ F b := by
  let D := T - c • 1
  obtain ⟨y, hy, he⟩ := exists_sub_apply_mem_of_isUnit (T := D) (μ := fun i ↦ μ i - c)
    hF hab (sub_scalar_on_graded c hT) hu (x := D x) hx
  refine ⟨x - y, by simpa using (F a).neg_mem hy, ?_⟩
  change D (x - y) ∈ F b
  rwa [map_sub]

/-- Two lifts with the same leading class and eigenvalue agree modulo the last term. -/
theorem sub_mem_of_sub_smul_mem (hF : Antitone F) (hab : a ≤ b)
    (hT : ∀ i ∈ Set.Ico a b, ∀ x ∈ F i, T x - μ i • x ∈ F (i + 1))
    {c : R} (hu : ∀ i ∈ Set.Ico a b, IsUnit (μ i - c))
    {x y : M} (hxy : x - y ∈ F a) (hx : T x - c • x ∈ F b)
    (hy : T y - c • y ∈ F b) : x - y ∈ F b := by
  apply mem_of_apply_mem_of_isUnit (T := T - c • 1) (μ := fun i ↦ μ i - c)
    hF hab (sub_scalar_on_graded c hT) hu hxy
  · rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, map_sub, smul_sub,
      sub_sub_sub_comm]
    exact (F b).sub_mem hx hy

/-- A class in degree `a` has a unique lift to an eigenclass modulo `F b`. Only the
difference of its own eigenvalue from each later scalar must be a unit. -/
theorem existsUnique_eigenclass (hF : Antitone F) (hab : a < b)
    (hT : ∀ i ∈ Set.Ico a b, ∀ x ∈ F i, T x - μ i • x ∈ F (i + 1))
    (hu : ∀ i ∈ Set.Ioo a b, IsUnit (μ i - μ a)) {x : M} (hx : x ∈ F a) :
    ∃! z : M ⧸ F b, ∃ y : M, (F b).mkQ y = z ∧ y - x ∈ F (a + 1) ∧
      T y - μ a • y ∈ F b := by
  have ha : a + 1 ≤ b := by omega
  have hi : Set.Ico (a + 1) b ⊆ Set.Ico a b := Set.Ico_subset_Ico_left (by omega)
  have hv : ∀ i ∈ Set.Ico (a + 1) b, IsUnit (μ i - μ a) := by
    rintro i ⟨hl, hr⟩
    exact hu i ⟨by omega, hr⟩
  obtain ⟨y, hy, he⟩ := exists_sub_mem_and_sub_smul_mem hF ha
    (fun i h ↦ hT i (hi h)) hv (hT a ⟨le_rfl, hab⟩ x hx)
  refine ⟨_, ⟨y, rfl, hy, he⟩, ?_⟩
  rintro _ ⟨w, rfl, hw, hw'⟩
  apply (Submodule.Quotient.eq _).mpr
  apply sub_mem_of_sub_smul_mem hF ha (fun i h ↦ hT i (hi h)) hv _ hw' he
  simpa only [sub_sub_sub_cancel_right] using (F (a + 1)).sub_mem hw hy

/-- The eigenclass lift is linear. The formula determines it on every representative,
so that taking a larger upper cutoff and then reducing gives the same answer. -/
theorem exists_linearMap_eigenclass (hF : Antitone F) (hab : a < b)
    (hT : ∀ i ∈ Set.Ico a b, ∀ x ∈ F i, T x - μ i • x ∈ F (i + 1))
    (hu : ∀ i ∈ Set.Ioo a b, IsUnit (μ i - μ a)) :
    ∃! L : F a →ₗ[R] M ⧸ F b, ∀ (x : F a) (y : M), y - x.val ∈ F (a + 1) →
      T y - μ a • y ∈ F b → L x = (F b).mkQ y := by
  classical
  have H (x : F a) := existsUnique_eigenclass hF hab hT hu x.property
  choose z hz using fun x ↦ (H x).exists
  have he (x : F a) (y : M) (h : y - x.val ∈ F (a + 1)) (h' : T y - μ a • y ∈ F b) :
      z x = (F b).mkQ y := (H x).unique (hz x) ⟨y, rfl, h, h'⟩
  refine ⟨{ toFun := z, map_add' := ?_, map_smul' := ?_ }, he, ?_⟩
  · intro x x'
    obtain ⟨y, hy, hx, ht⟩ := hz x
    obtain ⟨y', hy', hx', ht'⟩ := hz x'
    rw [← hy, ← hy', ← map_add]
    apply he
    · rw [Submodule.coe_add, add_sub_add_comm]
      exact (F (a + 1)).add_mem hx hx'
    · rw [map_add, smul_add, add_sub_add_comm]
      exact (F b).add_mem ht ht'
  · intro r x
    obtain ⟨y, hy, hx, ht⟩ := hz x
    rw [RingHom.id_apply, ← hy, ← map_smul]
    apply he
    · rw [Submodule.coe_smul_of_tower, ← smul_sub]
      exact (F (a + 1)).smul_mem r hx
    · rw [map_smul, smul_comm (μ a) r, ← smul_sub]
      exact (F b).smul_mem r ht
  · intro L hL
    apply LinearMap.ext
    intro x
    obtain ⟨y, hy, hx, ht⟩ := hz x
    exact (hL x y hx ht).trans hy

/-- Reduce a vector to degree `b` by subtracting an image of the shifted operator. -/
theorem exists_graded_residual (hF : Antitone F) (hab : a ≤ b)
    (hT : ∀ i ∈ Set.Icc a b, ∀ x ∈ F i, T x - μ i • x ∈ F (i + 1))
    (hu : ∀ i ∈ Set.Ico a b, IsUnit (μ i - μ b)) (x : F a) :
    ∃ y : F a, x.val - (T - μ b • 1) y.val ∈ F b := by
  obtain ⟨y, hy, hz⟩ := exists_sub_apply_mem_of_isUnit (μ := fun i ↦ μ i - μ b)
    hF hab (sub_scalar_on_graded (μ b) (μ := μ) (T := T)
      (fun i hi ↦ hT i ⟨hi.1, hi.2.le⟩)) hu x.property
  exact ⟨⟨y, hy⟩, hz⟩

/-- Extract the coefficient in degree `b` as a class modulo `F (b+1)`. The residual
after subtracting any multiple of `T - μ b` in the filtration that leaves a representative
in `F b` gives the same answer. Only separation from earlier degrees is needed. -/
theorem exists_linearMap_gradedCoefficient (hF : Antitone F) (hab : a ≤ b)
    (hT : ∀ i ∈ Set.Icc a b, ∀ x ∈ F i, T x - μ i • x ∈ F (i + 1))
    (hu : ∀ i ∈ Set.Ico a b, IsUnit (μ i - μ b)) :
    ∃! C : F a →ₗ[R] M ⧸ F (b + 1), ∀ (x y : F a),
      x.val - (T - μ b • 1) y.val ∈ F b →
      C x = (F (b + 1)).mkQ (x.val - (T - μ b • 1) y.val) := by
  let D := T - μ b • 1
  have hd := sub_scalar_on_graded (μ b) (a := a) (b := b) (F := F) (μ := μ) (T := T)
    (fun i hi ↦ hT i ⟨hi.1, hi.2.le⟩)
  choose f hf using exists_graded_residual hF hab hT hu
  let c (x : F a) := (F (b + 1)).mkQ (x.val - D (f x).val)
  have he (x y : F a) (hy : x.val - D y.val ∈ F b) :
      c x = (F (b + 1)).mkQ (x.val - D y.val) := by
    apply (Submodule.Quotient.eq _).mpr
    rw [sub_sub_sub_cancel_left, ← map_sub]
    apply hT b ⟨hab, le_rfl⟩
    apply mem_of_apply_mem_of_isUnit (μ := fun i ↦ μ i - μ b) hF hab hd hu
      ((F a).sub_mem y.property (f x).property)
    simpa only [map_sub, sub_sub_sub_cancel_left] using (F b).sub_mem (hf x) hy
  refine ⟨{ toFun := c, map_add' := ?_, map_smul' := ?_ }, he, ?_⟩
  · intro x z
    rw [he (x + z) (f x + f z)]
    · rw [Submodule.coe_add, Submodule.coe_add, map_add, add_sub_add_comm, map_add]
    · rw [Submodule.coe_add, Submodule.coe_add, map_add, add_sub_add_comm]
      exact (F b).add_mem (hf x) (hf z)
  · intro r x
    rw [he (r • x) (r • f x)]
    · rw [Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower, map_smul, ← smul_sub,
        map_smul, RingHom.id_apply]
    · rw [Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower, map_smul, ← smul_sub]
      exact (F b).smul_mem r (hf x)
  · intro C hC
    exact LinearMap.ext fun x ↦ hC x (f x) (hf x)

/-- The coefficient takes values in the image of its own filtration step in the quotient. -/
theorem exists_gradedCoefficient_map (hF : Antitone F) (hab : a ≤ b)
    (hT : ∀ i ∈ Set.Icc a b, ∀ x ∈ F i, T x - μ i • x ∈ F (i + 1))
    (hu : ∀ i ∈ Set.Ico a b, IsUnit (μ i - μ b)) :
    ∃ C : F a →ₗ[R] (F b).map (F (b + 1)).mkQ, ∀ (x y : F a),
      x.val - (T - μ b • 1) y.val ∈ F b →
      (C x).val = (F (b + 1)).mkQ (x.val - (T - μ b • 1) y.val) := by
  obtain ⟨C, hC, _⟩ := exists_linearMap_gradedCoefficient hF hab hT hu
  refine ⟨C.codRestrict _ ?_, hC⟩
  intro x
  obtain ⟨y, hy⟩ := exists_graded_residual hF hab hT hu x
  exact ⟨_, hy, (hC x y hy).symm⟩

/-- Coefficients detect the filtration on a finite interval. On each level `F i`
the corresponding map agrees with reduction modulo `F (i+1)`. -/
theorem exists_gradedCoefficients_ker (hF : Antitone F) (hab : a ≤ b)
    (hT : ∀ i ∈ Set.Ico a b, ∀ x ∈ F i, T x - μ i • x ∈ F (i + 1))
    (hu : ∀ i ∈ Set.Ico a b, ∀ j ∈ Set.Ico a i, IsUnit (μ j - μ i)) :
    ∃ C : ∀ i : Set.Ico a b, F a →ₗ[R] M ⧸ F (i.val + 1),
      (∀ i (x y : F a), x.val - (T - μ i.val • 1) y.val ∈ F i.val →
        C i x = (F (i.val + 1)).mkQ (x.val - (T - μ i.val • 1) y.val)) ∧
      ∀ x : F a, x.val ∈ F b ↔ ∀ i, C i x = 0 := by
  choose C hC using fun i : Set.Ico a b ↦ (exists_linearMap_gradedCoefficient
    (μ := μ) (T := T) hF i.property.1
    (fun j hj ↦ hT j ⟨hj.1, hj.2.trans_lt i.property.2⟩) (hu i i.property)).exists
  refine ⟨C, hC, fun x ↦ ?_⟩
  have he (i : Set.Ico a b) (hx : x.val ∈ F i.val) : C i x = 0 ↔ x.val ∈ F (i.val + 1) := by
    rw [hC i x 0 (by simpa using hx)]
    simp only [Submodule.coe_zero, map_zero, sub_zero, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
  constructor
  · intro hx i
    exact (he i (hF i.property.2.le hx)).mpr (hF (by have := i.property.2; omega) hx)
  intro hx
  suffices ∀ i, a ≤ i → i ≤ b → x.val ∈ F i from this b hab le_rfl
  intro i
  induction i using Int.inductionOn' (b := a) with
  | zero => exact fun _ _ ↦ x.property
  | pred i hi _ => intro h; omega
  | succ i hi ih =>
    intro _ hj
    exact (he ⟨i, hi, by omega⟩ (ih hi (by omega))).mp (hx _)

/-- For an exhaustive filtration the coefficient maps glue to a unique map on the
whole module. Only the degrees at or below the requested degree are involved. -/
theorem existsUnique_gradedCoefficient_of_exhaustive (hF : Antitone F)
    (hex : ∀ x, ∃ i, x ∈ F i)
    (hT : ∀ i ≤ b, ∀ x ∈ F i, T x - μ i • x ∈ F (i + 1))
    (hu : ∀ i < b, IsUnit (μ i - μ b)) :
    ∃! C : M →ₗ[R] M ⧸ F (b + 1), ∀ x y : M, x - (T - μ b • 1) y ∈ F b →
      C x = (F (b + 1)).mkQ (x - (T - μ b • 1) y) := by
  let S (i : Set.Iic b) := F i.val
  have dir : Directed (· ≤ ·) S := fun i j ↦
    ⟨i ⊓ j, hF (min_le_left _ _), hF (min_le_right _ _)⟩
  have hall (x : M) : ∃ i, x ∈ S i := by
    obtain ⟨i, hi⟩ := hex x
    exact ⟨⟨min i b, min_le_right i b⟩, hF (min_le_left _ _) hi⟩
  have htop : ⊤ ≤ iSup S := by
    intro x _
    obtain ⟨i, hi⟩ := hall x
    exact Submodule.mem_iSup_of_mem i hi
  choose C hC huniq using fun i : Set.Iic b ↦
    (exists_linearMap_gradedCoefficient (T := T) (μ := μ) hF i.property
      (fun j hj ↦ hT j hj.2) (fun j hj ↦ hu j hj.2))
  have hc (i j : Set.Iic b) (h : S i ≤ S j) :
      C i = (C j).comp (Submodule.inclusion h) := by
    symm
    apply huniq i
    exact fun x y hy ↦ hC j (Submodule.inclusion h x) (Submodule.inclusion h y) hy
  let L := Submodule.iSupLift S dir C hc ⊤ htop ∘ₗ
    (Submodule.topEquiv (R := R) (M := M)).symm.toLinearMap
  have hl (x : M) {i : Set.Iic b} (hx : x ∈ S i) : L x = C i ⟨x, hx⟩ :=
    Submodule.iSupLift_of_mem (i := i) _ hx
  refine ⟨L, ?_, ?_⟩
  · intro x y hy
    obtain ⟨i, hi⟩ := hall x
    obtain ⟨j, hj⟩ := hall y
    obtain ⟨k, hik, hjk⟩ := dir i j
    rw [hl x (hik hi)]
    exact hC k _ ⟨y, hjk hj⟩ hy
  · intro D hD
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨i, hi⟩ := hall x
    have he : D.comp (S i).subtype = C i :=
      huniq i _ (fun y z hz ↦ hD y.val z.val hz)
    exact (LinearMap.congr_fun he ⟨x, hi⟩).trans (hl x hi).symm

/-- For an exhaustive filtration each graded coefficient is defined on the entire
module, takes all values in its graded piece and vanishes on the next step.
The joint kernel of all coefficients below a cutoff is exactly that cutoff step. -/
theorem exists_gradedCoefficients_of_exhaustive (hF : Antitone F)
    (hex : ∀ x, ∃ i, x ∈ F i)
    (hT : ∀ i, ∀ x ∈ F i, T x - μ i • x ∈ F (i + 1))
    (hu : ∀ i j, j < i → IsUnit (μ j - μ i)) :
    ∃ C : ∀ i, M →ₗ[R] (F i).map (F (i + 1)).mkQ,
      (∀ i x y, x - (T - μ i • 1) y ∈ F i →
        (C i x).val = (F (i + 1)).mkQ (x - (T - μ i • 1) y)) ∧
      (∀ i, Function.Surjective (C i)) ∧ ∀ b x, x ∈ F b ↔ ∀ i < b, C i x = 0 := by
  choose D hD using fun i ↦ (existsUnique_gradedCoefficient_of_exhaustive
    (T := T) (μ := μ) hF hex (fun j _ ↦ hT j) (hu i)).exists
  have hr (i : ℤ) (x : M) : D i x ∈ (F i).map (F (i + 1)).mkQ := by
    obtain ⟨a, ha⟩ := hex x
    obtain ⟨y, hy⟩ := exists_graded_residual (T := T) (μ := μ) hF (min_le_right a i)
      (fun j _ ↦ hT j) (fun j hj ↦ hu i j hj.2) ⟨x, hF (min_le_left _ _) ha⟩
    exact ⟨_, hy, (hD i x y.val hy).symm⟩
  let C := fun i ↦ (D i).codRestrict _ (hr i)
  have he (i : ℤ) (x : M) (hx : x ∈ F i) : (C i x).val = (F (i + 1)).mkQ x := by
    simpa [C] using hD i x 0 (by simpa using hx)
  refine ⟨C, hD, ?_, ?_⟩
  · intro i z
    obtain ⟨x, hx, hz⟩ := z.property
    exact ⟨x, Subtype.ext ((he i x hx).trans hz)⟩
  intro b x
  constructor
  · intro hx i hi
    rw [← Subtype.val_inj, he i x (hF hi.le hx), Submodule.coe_zero,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hF (by omega) hx
  intro hz
  obtain ⟨a, ha⟩ := hex x
  let l := min a b
  let z : F l := ⟨x, hF (min_le_left _ _) ha⟩
  obtain ⟨E, hE, hk⟩ := exists_gradedCoefficients_ker (T := T) (μ := μ) hF (min_le_right a b)
    (fun j _ ↦ hT j) (fun i _ j hj ↦ hu i j hj.2)
  apply (hk z).mpr
  intro i
  obtain ⟨y, hy⟩ := exists_graded_residual (T := T) (μ := μ) hF i.property.1
    (fun j _ ↦ hT j) (fun j hj ↦ hu i j hj.2) z
  rw [hE i z y hy, ← hD i z.val y.val hy]
  exact congrArg Subtype.val (hz i i.property.2)

/-- A semilinear map carries the coefficient at one degree to a coefficient of the
target if it preserves the two relevant steps and carries shifted images into shifted
images. The filtrations, degrees and rings may differ. -/
theorem mapQ_gradedCoefficient_of_exhaustive
    {S N : Type*} [CommRing S] [AddCommGroup N] [Module S N] {σ : R →+* S}
    {G : ℤ → Submodule S N} {U : Module.End S N} {c : ℤ} {ν : S}
    (hF : Antitone F) (hex : ∀ x, ∃ i, x ∈ F i)
    (hT : ∀ i ≤ b, ∀ x ∈ F i, T x - μ i • x ∈ F (i + 1))
    (hu : ∀ i < b, IsUnit (μ i - μ b))
    {C : M →ₗ[R] M ⧸ F (b + 1)}
    (hC : ∀ x y, x - (T - μ b • 1) y ∈ F b →
      C x = (F (b + 1)).mkQ (x - (T - μ b • 1) y))
    {D : N →ₗ[S] N ⧸ G (c + 1)}
    (hD : ∀ x y, x - (U - ν • 1) y ∈ G c →
      D x = (G (c + 1)).mkQ (x - (U - ν • 1) y))
    (f : M →ₛₗ[σ] N) (hf : F b ≤ (G c).comap f)
    (hf' : F (b + 1) ≤ (G (c + 1)).comap f)
    (hr : LinearMap.range (T - μ b • 1) ≤ (LinearMap.range (U - ν • 1)).comap f) (x : M) :
    (F (b + 1)).mapQ (G (c + 1)) f hf' (C x) = D (f x) := by
  obtain ⟨a, ha⟩ := hex x
  obtain ⟨y, hy⟩ := exists_graded_residual (T := T) (μ := μ) hF (min_le_right a b)
    (fun j hj ↦ hT j hj.2) (fun j hj ↦ hu j hj.2) ⟨x, hF (min_le_left _ _) ha⟩
  obtain ⟨z, hz⟩ := hr (LinearMap.mem_range_self _ y.val)
  have he : f x - (U - ν • 1) z = f (x - (T - μ b • 1) y.val) := by rw [hz, map_sub]
  rw [hC x y.val hy, hD (f x) z (he.symm ▸ (show f (x - (T - μ b • 1) y.val) ∈ G c from hf hy)),
    he, Submodule.mkQ_apply, Submodule.mapQ_apply, Submodule.mkQ_apply]

end Module.End
