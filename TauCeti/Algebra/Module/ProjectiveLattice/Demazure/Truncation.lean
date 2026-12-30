/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice.Demazure
public import TauCeti.Algebra.Module.ProjectiveLattice.Minuscule

/-!
# Truncating the chain of a lattice with a Demazure filtration

Let `ϖ` be a nonzerodivisor of a commutative ring `B` which becomes invertible in `K`, and `Λ₀` a
finite projective `B`-lattice in a `K`-module `V`. A sublattice of `Λ₀` with a Demazure filtration
of type `μ` for the ideal `(ϖ)` is a chain of lattices `Λ₀ = L 0 ⊇ L 1 ⊇ ⋯` with
`ϖ L i ⊆ L (i + 1)` whose quotients `L i ⧸ L (i + 1)` are finite projective over `B ⧸ (ϖ)` of ranks
`#{j | i < μ j}`. Its first `m` steps form a point whose type `j ↦ min (μ j) m` consists of the
first `m` columns of `μ`
(`TauCeti.ProjectiveLattice.DemazureSublattice.truncate`).

If all parts of `μ` are at most `m + 1`, a chain is its truncation followed by one more lattice
`L (m + 1)`. This lattice is the kernel of an arbitrary quotient of `L m ⧸ ϖ L m` which is finite
projective of rank `#{j | m < μ j}` over `B ⧸ (ϖ)`. So the fibres of the truncation are the sets of
points of Grassmannians (`TauCeti.ProjectiveLattice.DemazureSublattice.truncateFiberEquiv`).

For lattices in `B[1/n]^κ` and `ϖ = n`, truncation commutes with base change along ring maps
`f : B → B'`, and the fibre over the base change of a point `y` with lattice `Λ` consists of the
quotients of `(B' ⊗ Λ) ⧸ n`, naturally in `B'`
(`TauCeti.ProjectiveLattice.DemazureSublattice.truncateFiberAwayNatCastEquiv`).

## Main definitions

* `TauCeti.ProjectiveLattice.DemazureSublattice.truncate`: the first `m` steps of a chain.
* `TauCeti.ProjectiveLattice.DemazureSublattice.snoc`: a chain extended by one step.
* `TauCeti.ProjectiveLattice.DemazureSublattice.lastStep`: the last step of a chain, as a point of a
  Grassmannian.
* `TauCeti.ProjectiveLattice.DemazureSublattice.truncateFiberEquiv`: the fibres of the truncation.
* `TauCeti.ProjectiveLattice.DemazureSublattice.truncateFiberAwayNatCastEquiv`: the fibre over a
  base change.

## Main results

* `TauCeti.ProjectiveLattice.DemazureSublattice.isMinusculeModification_stepLattice`: every member
  of a chain is a minuscule modification of the one before it.
* `TauCeti.ProjectiveLattice.DemazureSublattice.stepLattice_one_bijective`: points of a type with
  parts at most one are minuscule modifications of `Λ₀`.
* `TauCeti.ProjectiveLattice.DemazureSublattice.eq_of_truncate_eq`: a chain of `m + 1` steps is
  determined by its truncation and the lattice `L (m + 1)`.
* `TauCeti.ProjectiveLattice.DemazureSublattice.existsUnique_truncate_eq_and_mem_step_iff`: the
  chain can be extended along a semilinear surjection from its lattice.
* `TauCeti.ProjectiveLattice.DemazureSublattice.truncate_awayNatCastBaseChange`: truncation commutes
  with base change.
* `TauCeti.ProjectiveLattice.DemazureSublattice.coe_truncateFiberAwayNatCastEquiv_of_comapMkQ_eq`:
  the fibre over a base change is natural.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §§7–8.
* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), §1.
-/

public section

open Finset Module TensorProduct
open scoped Module.Grassmannian

namespace TauCeti.ProjectiveLattice

variable {B K V : Type*} [CommRing B] [CommRing K] [Algebra B K]
variable [AddCommGroup V] [Module B V] [Module K V] [IsScalarTower B K V]
variable {ϖ : B}

namespace DemazureSublattice

variable {ι : Type*} [Fintype ι] {μ : ι → ℕ} {Λ₀ : ProjectiveLattice B K V} {m : ℕ}

/-- The conditions of `ofSteps` on the quotient `P ⧸ Q` of two members of a chain. -/
private def IsGraded (I : Ideal B) (P Q : Submodule B V) (r : ℕ) : Prop :=
  Module.Finite (B ⧸ I) ((B ⧸ I) ⊗[B] (↥P ⧸ Q.comap P.subtype)) ∧
    Module.Projective (B ⧸ I) ((B ⧸ I) ⊗[B] (↥P ⧸ Q.comap P.subtype)) ∧
      ∀ 𝔭, rankAtStalk (R := B ⧸ I) ((B ⧸ I) ⊗[B] (↥P ⧸ Q.comap P.subtype)) 𝔭 = r

private theorem isGraded_self (I : Ideal B) (P : Submodule B V) : IsGraded I P P 0 := by
  have : Subsingleton (↥P ⧸ P.comap P.subtype) := by
    rw [Submodule.comap_subtype_self]
    infer_instance
  exact ⟨inferInstance, inferInstance, fun _ ↦ by simp⟩

/-- Each member `L (i + 1)` of the chain of a point of type `μ` is a minuscule modification of the
member `L i` before it, of rank `#{j | i < μ j}`. -/
theorem isMinusculeModification_stepLattice (hϖ : ϖ ∈ nonZeroDivisors B)
    (x : DemazureSublattice (Ideal.span {ϖ}) μ Λ₀) (i : ℕ) :
    IsMinusculeModification ϖ #{j | i < μ j} (x.stepLattice hϖ i) (x.stepLattice hϖ (i + 1)) := by
  have hle := x.step_antitone i.le_succ
  have h := x.finite_projective_rankAtStalk_stepQuotient i
  rw [← toSubmodule_stepLattice hϖ x i, ← toSubmodule_stepLattice hϖ x (i + 1)] at h hle
  refine ⟨toSubmodule_le_toSubmodule.1 hle, fun v hv ↦ ?_, h.2.1, h.2.2⟩
  rw [mem_stepLattice] at hv ⊢
  exact x.smul_step_le i (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self ϖ) hv)

/-- The member `L 1` of the chain of a point of type `μ` is a minuscule modification of `Λ₀`, of
rank `#{j | 0 < μ j}`. -/
theorem isMinusculeModification_stepLattice_one (hϖ : ϖ ∈ nonZeroDivisors B)
    (x : DemazureSublattice (Ideal.span {ϖ}) μ Λ₀) :
    IsMinusculeModification ϖ #{j | 0 < μ j} Λ₀ (x.stepLattice hϖ 1) := by
  simpa using x.isMinusculeModification_stepLattice hϖ 0

section Truncate

variable (hϖ : ϖ ∈ nonZeroDivisors B) (m)

/-- **Truncating the chain.** The first `m` steps `Λ₀ = L 0 ⊇ L 1 ⊇ ⋯ ⊇ L m` of the chain of a point
of type `μ` form a point whose lattice is `L m` and whose type `j ↦ min (μ j) m` consists of the
first `m` columns of `μ`. -/
noncomputable def truncate (x : DemazureSublattice (Ideal.span {ϖ}) μ Λ₀) :
    DemazureSublattice (Ideal.span {ϖ}) (fun j ↦ min (μ j) m) Λ₀ :=
  have hgr i : IsGraded (Ideal.span {ϖ}) (x.step (min i m)) (x.step (min (i + 1) m))
      #{j | i < min (μ j) m} := by
    rcases lt_or_ge i m with hi | hi
    · rw [min_eq_left hi.le, min_eq_left hi]
      simp only [lt_min_iff, hi, and_true]
      exact x.finite_projective_rankAtStalk_stepQuotient i
    · rw [min_eq_right hi, min_eq_right (hi.trans i.le_succ)]
      simpa [hi.not_gt] using isGraded_self _ _
  ofSteps (fun i ↦ x.step (min i m)) (x.stepLattice hϖ m) (by simp)
    (fun i ↦ x.step_antitone (min_le_min_right m i.le_succ))
    (fun i ↦ by
      rcases lt_or_ge i m with hi | hi
      · rw [min_eq_left hi.le, min_eq_left hi]
        exact x.smul_step_le i
      · rw [min_eq_right hi, min_eq_right (hi.trans i.le_succ)]
        exact Submodule.smul_le_right)
    (fun i hi ↦ by
      rw [toSubmodule_stepLattice]
      rcases le_or_gt m i with h | h
      · rw [min_eq_right h]
      · -- Every part of `μ` is at most `i < m`, so the chain is constant from `i` on.
        have hμ j : μ j ≤ i := (min_le_iff.mp (hi j)).resolve_right h.not_ge
        rw [min_eq_left h.le, x.step_eq_of_forall_le hμ,
          x.step_eq_of_forall_le fun j ↦ (hμ j).trans h.le])
    (fun i ↦ (hgr i).1) (fun i ↦ (hgr i).2.1) fun i ↦ (hgr i).2.2

/-- The chain of the truncation is the chain of `x` up to the index `m`, and constant after it. -/
@[simp]
theorem step_truncate (x : DemazureSublattice (Ideal.span {ϖ}) μ Λ₀) (i : ℕ) :
    (x.truncate m hϖ).step i = x.step (min i m) :=
  step_ofSteps ..

/-- The lattice of the truncation is the member `L m` of the chain. -/
@[simp]
theorem lattice_truncate (x : DemazureSublattice (Ideal.span {ϖ}) μ Λ₀) :
    (x.truncate m hϖ).lattice = x.stepLattice hϖ m :=
  lattice_ofSteps ..

/-- If `y` is the truncation of `x` at `m`, the lattice of `y` is the member `L m` of the chain of
`x`. -/
theorem lattice_eq_step_of_truncate_eq {x : DemazureSublattice (Ideal.span {ϖ}) μ Λ₀}
    {y : DemazureSublattice (Ideal.span {ϖ}) (fun j ↦ min (μ j) m) Λ₀} (h : x.truncate m hϖ = y) :
    y.lattice.toSubmodule = x.step m := by
  rw [← h, lattice_truncate, toSubmodule_stepLattice]

/-- If `y` is the truncation of `x` at `m`, the member `L (m + 1)` of the chain of `x` is a
minuscule modification of the lattice of `y`. -/
theorem isMinusculeModification_stepLattice_of_truncate_eq
    {x : DemazureSublattice (Ideal.span {ϖ}) μ Λ₀}
    {y : DemazureSublattice (Ideal.span {ϖ}) (fun j ↦ min (μ j) m) Λ₀} (h : x.truncate m hϖ = y) :
    IsMinusculeModification ϖ #{j | m < μ j} y.lattice (x.stepLattice hϖ (m + 1)) := by
  rw [← h, lattice_truncate]
  exact x.isMinusculeModification_stepLattice hϖ m

end Truncate

/-- Let all parts of `μ` be at most `m + 1`. A point of type `μ` is determined by its truncation at
`m` and the next member `L (m + 1)` of its chain. -/
theorem eq_of_truncate_eq (hμ : ∀ j, μ j ≤ m + 1)
    {x x' : DemazureSublattice (Ideal.span {ϖ}) μ Λ₀} {hϖ : ϖ ∈ nonZeroDivisors B}
    (h : x.truncate m hϖ = x'.truncate m hϖ) (hstep : x.step (m + 1) = x'.step (m + 1)) :
    x = x' := by
  ext1 i
  rcases le_or_gt i m with hi | hi
  · simpa [min_eq_left hi] using congr(($h).step i)
  · have hi (j) : μ j ≤ i := (hμ j).trans hi
    rw [x.step_eq_of_forall_le hi, x'.step_eq_of_forall_le hi, ← x.step_eq_of_forall_le hμ,
      ← x'.step_eq_of_forall_le hμ, hstep]

/-- **Points with parts at most one.** If all parts of `μ` are at most one, a point of type `μ` is
the same as a minuscule modification of `Λ₀` of rank `#{j | 0 < μ j}`, the member `L 1` of its
chain. -/
theorem stepLattice_one_bijective (hϖ : ϖ ∈ nonZeroDivisors B) (hμ : ∀ j, μ j ≤ 1) :
    Function.Bijective fun x : DemazureSublattice (Ideal.span {ϖ}) μ Λ₀ ↦
      (⟨x.stepLattice hϖ 1, x.isMinusculeModification_stepLattice_one hϖ⟩ :
        {Λ : ProjectiveLattice B K V // IsMinusculeModification ϖ #{j | 0 < μ j} Λ₀ Λ}) := by
  refine ⟨fun x y h ↦ eq_of_truncate_eq (m := 0) (hϖ := hϖ) hμ (by ext1 i; simp) ?_,
    fun ⟨Λ, hΛ⟩ ↦ ?_⟩
  · simpa [← toSubmodule_inj] using h
  · obtain ⟨hle, ⟨F⟩⟩ := (isMinusculeModification_iff_nonempty_demazureFiltration hμ).1 hΛ
    exact ⟨⟨Λ, hle, F⟩, Subtype.ext <| toSubmodule_injective <|
      (toSubmodule_stepLattice ..).trans (step_eq_of_forall_le _ hμ)⟩

/-- **Truncation commutes with base change.** For lattices in `B[1/n]^κ` and `f : B →+* B'`, the
truncation of the base change of `x` along `f` is the base change of the truncation. -/
theorem truncate_awayNatCastBaseChange {B B' : Type*} [CommRing B] [CommRing B'] {n : ℕ}
    {κ : Type*} [Finite κ] [FaithfulSMul B' (Localization.Away (n : B'))]
    {Λ₀ : ProjectiveLattice B (Localization.Away (n : B)) (κ → Localization.Away (n : B))}
    {Λ₀' : ProjectiveLattice B' (Localization.Away (n : B')) (κ → Localization.Away (n : B'))}
    (f : B →+* B') (h : Λ₀.awayNatCastBaseChange f = Λ₀') (hn : (n : B) ∈ nonZeroDivisors B)
    (hn' : (n : B') ∈ nonZeroDivisors B') (x : DemazureSublattice (Ideal.span {(n : B)}) μ Λ₀) :
    (x.awayNatCastBaseChange f h).truncate m hn' = (x.truncate m hn).awayNatCastBaseChange f h := by
  ext1 i
  simp only [step_truncate, step_awayNatCastBaseChange]

section Snoc

variable (hϖ : ϖ ∈ nonZeroDivisors B) (hK : IsUnit (algebraMap B K ϖ)) (hμ : ∀ j, μ j ≤ m + 1)
  (y : DemazureSublattice (Ideal.span {ϖ}) (fun j ↦ min (μ j) m) Λ₀)

section

variable (x : G(#{j | m < μ j}, y.lattice.toSubmodule ⧸
  Ideal.span {ϖ} • (⊤ : Submodule B y.lattice.toSubmodule); B ⧸ Ideal.span {ϖ}))

/-- The chain of `snoc`. -/
private def snocStep (i : ℕ) : Submodule B V :=
  if i ≤ m then y.step i else (ofGrassmannian hϖ hK y.lattice x).toSubmodule

private theorem snocStep_of_le {i : ℕ} (hi : i ≤ m) : snocStep hϖ hK y x i = y.step i :=
  ite_eq_left hi

private theorem snocStep_of_lt {i : ℕ} (hi : m < i) :
    snocStep hϖ hK y x i = (ofGrassmannian hϖ hK y.lattice x).toSubmodule :=
  ite_eq_right hi.not_ge

private theorem step_eq_lattice : y.step m = y.lattice.toSubmodule :=
  y.step_eq_of_forall_le fun _ ↦ min_le_right _ _

include hμ in
private theorem isGraded_snocStep (i : ℕ) :
    IsGraded (Ideal.span {ϖ}) (snocStep hϖ hK y x i) (snocStep hϖ hK y x (i + 1))
      #{j | i < μ j} := by
  rcases lt_trichotomy i m with hi | rfl | hi
  · rw [snocStep_of_le hϖ hK y x hi.le, snocStep_of_le hϖ hK y x hi]
    have h := y.finite_projective_rankAtStalk_stepQuotient i
    simp only [lt_min_iff, hi, and_true] at h
    exact h
  · rw [snocStep_of_le hϖ hK y x le_rfl, snocStep_of_lt hϖ hK y x i.lt_succ_self, step_eq_lattice]
    have h := isMinusculeModification_ofGrassmannian hϖ hK y.lattice x
    exact ⟨inferInstance, h.projective, h.rankAtStalk_eq⟩
  · rw [snocStep_of_lt hϖ hK y x hi, snocStep_of_lt hϖ hK y x (hi.trans i.lt_succ_self)]
    have h : #{j | i < μ j} = 0 := by
      simpa [filter_eq_empty_iff] using fun j ↦ (hμ j).trans hi
    exact h ▸ isGraded_self _ _

/-- If all parts of `μ` are at most `i`, the member `i` of the chain of `snoc` is the lattice
attached to `x`. -/
private theorem snocStep_eq (i : ℕ) (hi : ∀ j, μ j ≤ i) :
    snocStep hϖ hK y x i = (ofGrassmannian hϖ hK y.lattice x).toSubmodule := by
  rcases le_or_gt i m with h | h
  · have hrank : rankAtStalk (R := B ⧸ Ideal.span {ϖ}) ((y.lattice.toSubmodule ⧸
        Ideal.span {ϖ} • (⊤ : Submodule B y.lattice.toSubmodule)) ⧸ x.toSubmodule) = 0 :=
      funext fun 𝔭 ↦ by
        rw [x.rankAtStalk_eq 𝔭, Pi.zero_apply, card_eq_zero, filter_eq_empty_iff]
        exact fun j _ ↦ ((hi j).trans h).not_gt
    have hx : x.toSubmodule = ⊤ := Submodule.Quotient.subsingleton_iff.1
      (rankAtStalk_eq_zero_iff_subsingleton.1 hrank)
    rw [snocStep_of_le hϖ hK y x h, toSubmodule_ofGrassmannian, Grassmannian.comapMkQ_def, hx,
      Submodule.restrictScalars_top, Submodule.comap_top, Submodule.map_subtype_top,
      y.step_eq_of_forall_le fun j ↦ (min_le_left _ _).trans (hi j)]
  · exact snocStep_of_lt hϖ hK y x h

/-- **Extending a chain by one step.** Let `y` be a point whose type consists of the first `m`
columns of `μ`, where all parts of `μ` are at most `m + 1`, and let `x` be a quotient of
`Λ ⧸ ϖ Λ` of rank `#{j | m < μ j}`, for `Λ` the lattice of `y`. The chain of `y` followed by the
kernel of `Λ → (Λ ⧸ ϖ Λ) ⧸ x` is a point of type `μ`. -/
noncomputable def snoc : DemazureSublattice (Ideal.span {ϖ}) μ Λ₀ :=
  ofSteps (snocStep hϖ hK y x) (ofGrassmannian hϖ hK y.lattice x)
    ((snocStep_of_le hϖ hK y x m.zero_le).trans y.step_zero)
    (fun i ↦ by
      rcases lt_trichotomy i m with hi | rfl | hi
      · rw [snocStep_of_le hϖ hK y x hi.le, snocStep_of_le hϖ hK y x hi]
        exact y.step_antitone i.le_succ
      · rw [snocStep_of_le hϖ hK y x le_rfl, snocStep_of_lt hϖ hK y x i.lt_succ_self,
          step_eq_lattice, toSubmodule_le_toSubmodule]
        exact (isMinusculeModification_ofGrassmannian hϖ hK y.lattice x).le
      · rw [snocStep_of_lt hϖ hK y x hi, snocStep_of_lt hϖ hK y x (hi.trans i.lt_succ_self)])
    (fun i ↦ by
      rcases lt_trichotomy i m with hi | rfl | hi
      · rw [snocStep_of_le hϖ hK y x hi.le, snocStep_of_le hϖ hK y x hi]
        exact y.smul_step_le i
      · rw [snocStep_of_le hϖ hK y x le_rfl, snocStep_of_lt hϖ hK y x i.lt_succ_self,
          step_eq_lattice]
        have h := (isMinusculeModification_ofGrassmannian hϖ hK y.lattice x).smul_top_le
        rwa [← Submodule.map_le_iff_le_comap, Submodule.map_smul'', Submodule.map_subtype_top] at h
      · rw [snocStep_of_lt hϖ hK y x hi, snocStep_of_lt hϖ hK y x (hi.trans i.lt_succ_self)]
        exact Submodule.smul_le_right)
    (snocStep_eq hϖ hK y x)
    (fun i ↦ (isGraded_snocStep hϖ hK hμ y x i).1)
    (fun i ↦ (isGraded_snocStep hϖ hK hμ y x i).2.1)
    fun i ↦ (isGraded_snocStep hϖ hK hμ y x i).2.2

/-- Up to the index `m`, the chain of `snoc` is the chain of `y`. -/
theorem step_snoc_of_le {i : ℕ} (hi : i ≤ m) : (snoc hϖ hK hμ y x).step i = y.step i :=
  (step_ofSteps ..).trans (snocStep_of_le hϖ hK y x hi)

/-- After the index `m`, the chain of `snoc` is the kernel of `Λ → (Λ ⧸ ϖ Λ) ⧸ x`, for `Λ` the
lattice of `y`. -/
theorem step_snoc_of_lt {i : ℕ} (hi : m < i) :
    (snoc hϖ hK hμ y x).step i = x.comapMkQ.map y.lattice.toSubmodule.subtype :=
  (step_ofSteps ..).trans <|
    (snocStep_of_lt hϖ hK y x hi).trans (toSubmodule_ofGrassmannian ..)

/-- The lattice of `snoc` is the sublattice of the lattice of `y` defined by `x`. -/
@[simp]
theorem lattice_snoc : (snoc hϖ hK hμ y x).lattice = ofGrassmannian hϖ hK y.lattice x :=
  lattice_ofSteps ..

/-- The truncation of `snoc` is `y`. -/
@[simp]
theorem truncate_snoc : (snoc hϖ hK hμ y x).truncate m hϖ = y := by
  ext1 i
  rw [step_truncate, step_snoc_of_le hϖ hK hμ y x (min_le_right i m)]
  rcases le_total i m with hi | hi
  · rw [min_eq_left hi]
  · rw [min_eq_right hi, step_eq_lattice,
      y.step_eq_of_forall_le fun j ↦ (min_le_right _ _).trans hi]

end

/-- **The last step of a chain**, as a point of the Grassmannian: if the truncation of `x` at `m` is
`y`, with lattice `Λ = L m`, then `Λ ⧸ L (m + 1)` is a quotient of `Λ ⧸ ϖ Λ` which is finite
projective of rank `#{j | m < μ j}` over `B ⧸ (ϖ)`. -/
noncomputable def lastStep (x : DemazureSublattice (Ideal.span {ϖ}) μ Λ₀)
    (h : x.truncate m hϖ = y) :
    G(#{j | m < μ j}, y.lattice.toSubmodule ⧸
      Ideal.span {ϖ} • (⊤ : Submodule B y.lattice.toSubmodule); B ⧸ Ideal.span {ϖ}) :=
  (isMinusculeModification_stepLattice_of_truncate_eq m hϖ h).toGrassmannian

/-- The kernel of the last step is `L (m + 1)`, as a submodule of `Λ = L m`. -/
@[simp]
theorem comapMkQ_lastStep (x : DemazureSublattice (Ideal.span {ϖ}) μ Λ₀)
    (h : x.truncate m hϖ = y) : (lastStep hϖ y x h).comapMkQ =
      (x.step (m + 1)).comap y.lattice.toSubmodule.subtype := by
  rw [lastStep, IsMinusculeModification.comapMkQ_toGrassmannian, toSubmodule_stepLattice]

/-- The lattice attached to the last step is `L (m + 1)`. -/
@[simp]
theorem ofGrassmannian_lastStep (x : DemazureSublattice (Ideal.span {ϖ}) μ Λ₀)
    (h : x.truncate m hϖ = y) :
    ofGrassmannian hϖ hK y.lattice (lastStep hϖ y x h) = x.stepLattice hϖ (m + 1) :=
  (isMinusculeModification_stepLattice_of_truncate_eq m hϖ h).ofGrassmannian_toGrassmannian hϖ hK

/-- **The fibres of truncation.** Let all parts of `μ` be at most `m + 1`. The points of type `μ`
with a given truncation `y` at `m` are the quotients of `Λ ⧸ ϖ Λ` which are finite projective of
rank `#{j | m < μ j}` over `B ⧸ (ϖ)`, for `Λ` the lattice of `y`. -/
noncomputable def truncateFiberEquiv :
    {x : DemazureSublattice (Ideal.span {ϖ}) μ Λ₀ // x.truncate m hϖ = y} ≃
      G(#{j | m < μ j}, y.lattice.toSubmodule ⧸
        Ideal.span {ϖ} • (⊤ : Submodule B y.lattice.toSubmodule); B ⧸ Ideal.span {ϖ}) where
  toFun x := lastStep hϖ y x.val x.property
  invFun x := ⟨snoc hϖ hK hμ y x, truncate_snoc hϖ hK hμ y x⟩
  left_inv := by
    rintro ⟨x, rfl⟩
    refine Subtype.ext (eq_of_truncate_eq hμ (truncate_snoc hϖ hK hμ _ _) ?_)
    rw [step_snoc_of_lt hϖ hK hμ _ _ m.lt_succ_self, ← toSubmodule_ofGrassmannian hϖ hK,
      ofGrassmannian_lastStep, toSubmodule_stepLattice]
  right_inv x := (minusculeModificationEquiv _ hϖ hK y.lattice).symm.injective <| Subtype.ext <| by
    rw [coe_minusculeModificationEquiv_symm_apply, coe_minusculeModificationEquiv_symm_apply,
      ofGrassmannian_lastStep, ← toSubmodule_inj, toSubmodule_stepLattice,
      step_snoc_of_lt hϖ hK hμ y x m.lt_succ_self, toSubmodule_ofGrassmannian]

/-- The point of the Grassmannian attached to a point of the fibre is its last step. -/
@[simp]
theorem truncateFiberEquiv_apply
    (x : {x : DemazureSublattice (Ideal.span {ϖ}) μ Λ₀ // x.truncate m hϖ = y}) :
    truncateFiberEquiv hϖ hK hμ y x = lastStep hϖ y x.val x.property :=
  (rfl)

/-- The point of the fibre attached to `x` is the chain of `y` extended by `x`. -/
@[simp]
theorem coe_truncateFiberEquiv_symm_apply
    (x : G(#{j | m < μ j}, y.lattice.toSubmodule ⧸
      Ideal.span {ϖ} • (⊤ : Submodule B y.lattice.toSubmodule); B ⧸ Ideal.span {ϖ})) :
    ((truncateFiberEquiv hϖ hK hμ y).symm x).val = snoc hϖ hK hμ y x :=
  (rfl)

include hK hμ in
variable {y} in
/-- **Extending a chain along a semilinear surjection.** Let all parts of `μ` be at most `m + 1`,
let `y` have lattice `Λ`, and let `ψ : Λ → M` be a surjection onto an `S`-module, semilinear over a
surjection `σ : B → S` with kernel `(ϖ)`. A point `N` of the Grassmannian of `M` over `S` comes from
exactly one point of type `μ` with truncation `y`: its chain continues with the preimage of `N`. -/
theorem existsUnique_truncate_eq_and_mem_step_iff {S M : Type*} [CommRing S] [AddCommGroup M]
    [Module S M] {σ : B →+* S} (hσ : Function.Surjective σ)
    (hI : RingHom.ker σ = Ideal.span {ϖ}) {ψ : y.lattice.toSubmodule →ₛₗ[σ] M}
    (hψ : Function.Surjective ψ) (N : G(#{j | m < μ j}, M; S)) :
    ∃! x : DemazureSublattice (Ideal.span {ϖ}) μ Λ₀, x.truncate m hϖ = y ∧
      ∀ v : y.lattice.toSubmodule, (v : V) ∈ x.step (m + 1) ↔ ψ v ∈ N.toSubmodule := by
  obtain ⟨g, hg⟩ := Grassmannian.exists_mem_comapMkQ_iff_apply_mem hσ hI hψ N
  refine ⟨snoc hϖ hK hμ y g, ⟨truncate_snoc .., fun v ↦ ?_⟩, fun x ⟨hx, hx'⟩ ↦ ?_⟩
  · rw [step_snoc_of_lt hϖ hK hμ y g m.lt_succ_self, ← hg]
    simp
  · refine congrArg Subtype.val ((truncateFiberEquiv hϖ hK hμ y).injective
      (a₁ := ⟨x, hx⟩) (a₂ := ⟨_, truncate_snoc hϖ hK hμ y g⟩)
        (Grassmannian.comapMkQ_injective (Submodule.ext fun v ↦ ?_)))
    rw [truncateFiberEquiv_apply, truncateFiberEquiv_apply, comapMkQ_lastStep, comapMkQ_lastStep,
      Submodule.mem_comap, Submodule.mem_comap, step_snoc_of_lt hϖ hK hμ y g m.lt_succ_self]
    simp [hx', hg]

end Snoc

section AwayNatCast

variable {B B' : Type*} [CommRing B] [CommRing B'] {n : ℕ} {κ : Type*} [Finite κ]
  [FaithfulSMul B' (Localization.Away (n : B'))]
  {Λ₀ : ProjectiveLattice B (Localization.Away (n : B)) (κ → Localization.Away (n : B))}
  {Λ₀' : ProjectiveLattice B' (Localization.Away (n : B')) (κ → Localization.Away (n : B'))}
  (f : B →+* B') (h : Λ₀.awayNatCastBaseChange f = Λ₀') (hn' : (n : B') ∈ nonZeroDivisors B')
  (hμ : ∀ j, μ j ≤ m + 1)
  (y : DemazureSublattice (Ideal.span {(n : B)}) (fun j ↦ min (μ j) m) Λ₀)

/-- **The fibre of truncation over a base change.** Let all parts of `μ` be at most `m + 1`, let `y`
be a point over `B` with lattice `Λ`, and `f : B →+* B'`. The points of type `μ` over `B'` whose
truncation at `m` is the base change of `y` are the quotients of `(B' ⊗ Λ) ⧸ n` which are finite
projective of rank `#{j | m < μ j}` over `B' ⧸ (n)`. -/
noncomputable def truncateFiberAwayNatCastEquiv :
    letI := f.toAlgebra
    G(#{j | m < μ j}, (B' ⊗[B] y.lattice.toSubmodule) ⧸
        Ideal.span {(n : B')} • (⊤ : Submodule B' (B' ⊗[B] y.lattice.toSubmodule));
        B' ⧸ Ideal.span {(n : B')}) ≃
      {x : DemazureSublattice (Ideal.span {(n : B')}) μ Λ₀' //
        x.truncate m hn' = y.awayNatCastBaseChange f h} :=
  letI := f.toAlgebra
  ((y.lattice.awayNatCastBaseChangeEquiv f ≪≫ₗ LinearEquiv.ofEq _ _
      (congrArg toSubmodule (y.lattice_awayNatCastBaseChange f h).symm)).grassmannianCongrSMulTop
        (Ideal.span {(n : B')})).trans
    (truncateFiberEquiv hn' (IsLocalization.Away.algebraMap_isUnit (n : B')) hμ _).symm

/-- After the index `m`, the chain of the point attached to `x` consists of the image in
`B'[1/n]^κ` of the kernel of `B' ⊗ Λ → ((B' ⊗ Λ) ⧸ n) ⧸ x`. -/
theorem step_truncateFiberAwayNatCastEquiv_of_lt {i : ℕ} (hi : m < i) :
    letI := f.toAlgebra
    ∀ x : G(#{j | m < μ j}, (B' ⊗[B] y.lattice.toSubmodule) ⧸
        Ideal.span {(n : B')} • (⊤ : Submodule B' (B' ⊗[B] y.lattice.toSubmodule));
        B' ⧸ Ideal.span {(n : B')}),
      (truncateFiberAwayNatCastEquiv f h hn' hμ y x).val.step i =
        x.comapMkQ.map ((y.lattice.awayNatCastBaseChange f).toSubmodule.subtype ∘ₗ
          (y.lattice.awayNatCastBaseChangeEquiv f).toLinearMap) := by
  let := f.toAlgebra
  intro x
  rw [truncateFiberAwayNatCastEquiv, Equiv.trans_apply, coe_truncateFiberEquiv_symm_apply,
    step_snoc_of_lt _ _ _ _ _ hi, Grassmannian.comapMkQ_grassmannianCongrSMulTop,
    ← Submodule.map_comp]
  refine congrArg (x.comapMkQ.map ·) (LinearMap.ext fun z ↦ ?_)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
    Submodule.subtype_apply, LinearEquiv.coe_ofEq_apply]

/-- **The fibre of truncation is natural.** Let `φ : B' → B''` be a map of `B`-algebras, for the
algebra structures defined by `f : B →+* B'` and `f' : B →+* B''`. If the kernel of `x'` in
`B'' ⊗ Λ` is spanned by the image of the kernel of `x` in `B' ⊗ Λ`, then the point attached to `x'`
is the base change along `φ` of the point attached to `x`. -/
theorem coe_truncateFiberAwayNatCastEquiv_of_comapMkQ_eq {B'' : Type*} [CommRing B'']
    [FaithfulSMul B'' (Localization.Away (n : B''))]
    {Λ₀'' : ProjectiveLattice B'' (Localization.Away (n : B'')) (κ → Localization.Away (n : B''))}
    (f' : B →+* B'') (h' : Λ₀.awayNatCastBaseChange f' = Λ₀'')
    (hn'' : (n : B'') ∈ nonZeroDivisors B'') :
    letI := f.toAlgebra
    letI := f'.toAlgebra
    ∀ (φ : B' →ₐ[B] B'') (hφ : Λ₀'.awayNatCastBaseChange (φ : B' →+* B'') = Λ₀'')
      (x : G(#{j | m < μ j}, (B' ⊗[B] y.lattice.toSubmodule) ⧸
        Ideal.span {(n : B')} • (⊤ : Submodule B' (B' ⊗[B] y.lattice.toSubmodule));
        B' ⧸ Ideal.span {(n : B')}))
      (x' : G(#{j | m < μ j}, (B'' ⊗[B] y.lattice.toSubmodule) ⧸
        Ideal.span {(n : B'')} • (⊤ : Submodule B'' (B'' ⊗[B] y.lattice.toSubmodule));
        B'' ⧸ Ideal.span {(n : B'')})),
      x'.comapMkQ = Submodule.span B''
          (φ.toLinearMap.rTensor y.lattice.toSubmodule '' (x.comapMkQ : Set _)) →
        (truncateFiberAwayNatCastEquiv f' h' hn'' hμ y x').val =
          (truncateFiberAwayNatCastEquiv f h hn' hμ y x).val.awayNatCastBaseChange φ hφ := by
  let := f.toAlgebra
  let := f'.toAlgebra
  intro φ hφ x x' hx
  have hf : (φ : B' →+* B'').comp f = f' := φ.comp_algebraMap
  refine eq_of_truncate_eq hμ (hϖ := hn'') ?_ ?_
  · rw [(truncateFiberAwayNatCastEquiv f' h' hn'' hμ y x').property,
      truncate_awayNatCastBaseChange _ hφ hn' hn'',
      (truncateFiberAwayNatCastEquiv f h hn' hμ y x).property, ← awayNatCastBaseChange_comp]
    simp only [hf]
  · rw [step_awayNatCastBaseChange,
      step_truncateFiberAwayNatCastEquiv_of_lt _ _ _ _ _ m.lt_succ_self,
      step_truncateFiberAwayNatCastEquiv_of_lt _ _ _ _ _ m.lt_succ_self, hx, Submodule.map_span,
      Submodule.map_coe, Set.image_image, Set.image_image]
    refine congrArg _ (Set.image_congr fun z _ ↦ ?_)
    simpa using awayNatCastBaseChangeEquiv_rTensor f f' y.lattice φ z

end AwayNatCast

end DemazureSublattice

end TauCeti.ProjectiveLattice
