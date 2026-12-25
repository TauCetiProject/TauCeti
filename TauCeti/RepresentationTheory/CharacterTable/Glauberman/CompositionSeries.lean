/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CompositionSeries.Basic
public import TauCeti.GroupTheory.GroupAction.FixedPoints
public import TauCeti.RepresentationTheory.CharacterTable.Glauberman.Cyclic.Correspondence
import TauCeti.GroupTheory.Solvable.Composition.Series

/-!
# Glauberman's correspondence along a composition series

Let a finite solvable group `S` act on a finite group `Γ` with coprime orders, and let
`1 = S₀ ⊴ S₁ ⊴ ⋯ ⊴ S_m = S` be a composition series of `S`. Each factor `S_{i+1} ⧸ S_i` is
cyclic of prime order and acts on `C_Γ(S_i)` coprimely, with fixed subgroup `C_Γ(S_{i+1})`.
Glauberman's construction (Glauberman 1968, Definition (a), p. 1477) starts from an irreducible
character `θ` of `C_Γ(S)` and walks down the series: the character `θ_i` of `C_Γ(S_i)` is the
inverse cyclic correspondent (`TauCeti.cyclicCorrespondentInv`) of `θ_{i+1}` for the factor
`S_{i+1} ⧸ S_i` acting on `C_Γ(S_i)`, and `Λ(θ) = θ_0` is a character of `C_Γ(1) = Γ`.

The characters `θ_i` live on different subgroups of `Γ`, so we record each of them as a function
on `Γ`, extended by zero off its subgroup; only its restriction to `C_Γ(S_i)` matters.

## Main definitions

* `TauCeti.glaubermanStep U T μ`: for subgroups `U ≤ T` of `S` with `U` normal in `T`, the inverse
  cyclic correspondent, for `T ⧸ U` acting on `C_Γ(U)`, of the restriction of `μ` to `C_Γ(T)`.
* `TauCeti.GroupCompositionSeries.glaubermanStage s θ i`: the character `θ_i` of `C_Γ(S_i)`.
* `TauCeti.GroupCompositionSeries.glaubermanLift s θ`: Glauberman's character `Λ(θ)` of `Γ`.

## Main results

* `TauCeti.GroupCompositionSeries.glaubermanStage_mem_irreducibleCharacters`: every stage `θ_i`
  is an irreducible character of `C_Γ(S_i)`.
* `TauCeti.GroupCompositionSeries.glaubermanLift_mem_irreducibleCharacters`: `Λ(θ)` is an
  irreducible character of `Γ`.
* `TauCeti.glaubermanStep_mem_irreducibleCharacters` and
  `TauCeti.eqOn_of_eqOn_glaubermanStep`: one step takes irreducible characters to irreducible
  characters, injectively.
* `TauCeti.restrict_glaubermanStep_mem_invariantIrreducibleCharacters` and
  `TauCeti.cyclicCorrespondent_restrict_glaubermanStep`: one step is an invariant irreducible
  character, and its cyclic correspondent is the input.
* `TauCeti.GroupCompositionSeries.glaubermanStage_apply_of_notMem` and
  `TauCeti.GroupCompositionSeries.glaubermanStage_eq_of_eqOn`: each stage `θ_i` vanishes off
  `C_Γ(S_i)`, so stages are determined by their values on `C_Γ(S_i)`.
* `TauCeti.GroupCompositionSeries.glaubermanLift_injOn`: `Λ` is injective on the irreducible
  characters of `C_Γ(S)`.

## References

* G. Glauberman, *Correspondences of characters for relatively prime operator groups*,
  Canad. J. Math. 20 (1968), 1465–1488, Definition (a), p. 1477.
* I. M. Isaacs, *Character Theory of Finite Groups*, Chapter 13.
-/

public section

open Subgroup

namespace TauCeti

variable {k Γ S : Type*} [Field k] [Group Γ] [Group S] [MulDistribMulAction S Γ]

/-- **One step of Glauberman's composition-series construction.** For subgroups `U ≤ T` of `S`
with `U` normal in `T`, the quotient `T ⧸ U` acts on `C_Γ(U)` with fixed subgroup `C_Γ(T)`. For
a function `μ` on `Γ`, this is the inverse cyclic correspondent, for `T ⧸ U` acting on `C_Γ(U)`,
of the restriction of `μ` to `C_Γ(T)`, extended by zero to `Γ`. When moreover `U ≤ T`, `T ⧸ U`
is cyclic, `T` is finite of order coprime to `|Γ|`, `Γ` is finite, `k` is algebraically closed of
characteristic zero and the restriction of `μ` to `C_Γ(T)` is an irreducible character, its
restriction to `C_Γ(U)` is an irreducible character of `C_Γ(U)`
(`TauCeti.glaubermanStep_mem_irreducibleCharacters`). -/
noncomputable def glaubermanStep (U T : Subgroup S) [(U.subgroupOf T).Normal] (μ : Γ → k) :
    Γ → k :=
  Function.extend (fun x : FixedPoints.subgroup (U.subgroupOf T) Γ ↦ (x : Γ))
    (cyclicCorrespondentInv (T ⧸ U.subgroupOf T)
      fun t ↦ μ ((t : FixedPoints.subgroup (U.subgroupOf T) Γ) : Γ)) 0

/-- On the fixed subgroup of `U`, viewed as a subgroup of `T` (this is `C_Γ(U)` when `U ≤ T`, by
`FixedPoints.subgroup_subgroupOf`), the step is the inverse cyclic correspondent of the
restriction of `μ`. -/
@[simp]
theorem glaubermanStep_apply_coe (U T : Subgroup S) [(U.subgroupOf T).Normal] (μ : Γ → k)
    (x : FixedPoints.subgroup (U.subgroupOf T) Γ) :
    glaubermanStep U T μ x = cyclicCorrespondentInv (T ⧸ U.subgroupOf T)
      (fun t ↦ μ ((t : FixedPoints.subgroup (U.subgroupOf T) Γ) : Γ)) x :=
  Subtype.val_injective.extend_apply _ _ x

/-- Off the fixed subgroup of `U`, viewed as a subgroup of `T`, the step vanishes. -/
@[simp]
theorem glaubermanStep_apply_of_notMem (U T : Subgroup S) [(U.subgroupOf T).Normal] (μ : Γ → k)
    {x : Γ} (hx : x ∉ FixedPoints.subgroup (U.subgroupOf T) Γ) : glaubermanStep U T μ x = 0 :=
  Function.extend_apply' _ _ _ fun ⟨y, hy⟩ ↦ hx (hy ▸ y.property)

/-- A step depends only on the restriction of the function to `C_Γ(T)`. -/
theorem glaubermanStep_congr {U T : Subgroup S} [(U.subgroupOf T).Normal] {μ ν : Γ → k}
    (h : Set.EqOn μ ν (FixedPoints.subgroup T Γ)) :
    glaubermanStep U T μ = glaubermanStep U T ν := by
  funext x
  by_cases hx : x ∈ FixedPoints.subgroup (U.subgroupOf T) Γ
  · rw [glaubermanStep_apply_coe U T μ ⟨x, hx⟩, glaubermanStep_apply_coe U T ν ⟨x, hx⟩]
    congr 1
    funext t
    exact h (FixedPoints.mem_subgroup_quotient_iff.1 t.property)
  · rw [glaubermanStep_apply_of_notMem U T μ hx, glaubermanStep_apply_of_notMem U T ν hx]

/-- A step depends only on the two subgroups, not on the proof of normality. -/
theorem glaubermanStep_congr_subgroup {U T U' T' : Subgroup S}
    {_ : (U.subgroupOf T).Normal} [(U'.subgroupOf T').Normal] (hU : U = U') (hT : T = T')
    (μ : Γ → k) : glaubermanStep U T μ = glaubermanStep U' T' μ := by
  subst hU hT
  rfl

/-- For `U ≤ T`, on `C_Γ(U)` the step is the inverse cyclic correspondent of the restriction
of `μ`. -/
theorem glaubermanStep_apply_of_mem_fixedPoints {U T : Subgroup S} [(U.subgroupOf T).Normal]
    (hUT : U ≤ T) (μ : Γ → k) {x : Γ} (hx : x ∈ FixedPoints.subgroup U Γ) :
    glaubermanStep U T μ x = cyclicCorrespondentInv (T ⧸ U.subgroupOf T)
      (fun t ↦ μ ((t : FixedPoints.subgroup (U.subgroupOf T) Γ) : Γ))
      (⟨x, by rwa [FixedPoints.subgroup_subgroupOf hUT]⟩ :
        FixedPoints.subgroup (U.subgroupOf T) Γ) :=
  glaubermanStep_apply_coe U T μ ⟨x, _⟩

/-- For `U ≤ T`, the step vanishes off `C_Γ(U)`. -/
theorem glaubermanStep_apply_of_notMem_fixedPoints {U T : Subgroup S} [(U.subgroupOf T).Normal]
    (hUT : U ≤ T) (μ : Γ → k) {x : Γ} (hx : x ∉ FixedPoints.subgroup U Γ) :
    glaubermanStep U T μ x = 0 :=
  glaubermanStep_apply_of_notMem U T μ (by rwa [FixedPoints.subgroup_subgroupOf hUT])

/-- The restriction to `C_Γ(T)` of `μ`, read on the fixed points of `T ⧸ U.subgroupOf T`
in the fixed subgroup of `U`, viewed as a subgroup of `T` (this is `C_Γ(U)` when `U ≤ T`),
is an irreducible character there when it is one of `C_Γ(T)`. -/
theorem _root_.Subgroup.restrict_quotientFixedPoints_mem_irreducibleCharacters (U T : Subgroup S)
    [(U.subgroupOf T).Normal] {μ : Γ → k}
    (hμ : (fun x : FixedPoints.subgroup T Γ ↦ μ x) ∈
      irreducibleCharacters k (FixedPoints.subgroup T Γ)) :
    (fun t : FixedPoints.subgroup (T ⧸ U.subgroupOf T) (FixedPoints.subgroup (U.subgroupOf T) Γ) ↦
      μ ((t : FixedPoints.subgroup (U.subgroupOf T) Γ) : Γ)) ∈ irreducibleCharacters k _ :=
  by simpa only [Function.comp_def, FixedPoints.coe_subgroupQuotientEquiv] using
    (MulEquiv.comp_mem_irreducibleCharacters_iff
      (FixedPoints.subgroupQuotientEquiv (H := U.subgroupOf T) (α := Γ))).2 hμ

namespace GroupCompositionSeries

variable (s : GroupCompositionSeries S)

/-- **The stages of Glauberman's composition-series construction** (Glauberman 1968,
Definition (a), p. 1477). For a character `θ` of `C_Γ(S)`, the stage at the top of the series is
`θ`, extended by zero to `Γ`, and the stage at `S_i` is `glaubermanStep S_i S_{i+1}` applied to
the stage at `S_{i+1}`. Its restriction to `C_Γ(S_i)` is an irreducible character when `S` is
solvable of order coprime to `|Γ|` and `θ` is irreducible
(`TauCeti.GroupCompositionSeries.glaubermanStage_mem_irreducibleCharacters`). -/
noncomputable def glaubermanStage (θ : FixedPoints.subgroup S Γ → k)
    (i : Fin (s.length + 1)) : Γ → k :=
  Fin.reverseInduction (motive := fun _ ↦ Γ → k)
    (Function.extend (fun x : FixedPoints.subgroup S Γ ↦ (x : Γ)) θ 0)
    (fun i μ ↦ glaubermanStep (s i.castSucc) (s i.succ) μ) i

/-- **Glauberman's character `Λ(θ)` of `Γ`** attached to a composition series of `S` and a
character `θ` of `C_Γ(S)`: the bottom stage of the construction, on `C_Γ(1) = Γ`
(Glauberman 1968, Definition (a), p. 1477). -/
noncomputable def glaubermanLift (θ : FixedPoints.subgroup S Γ → k) : Γ → k :=
  s.glaubermanStage θ 0

/-- The stage at the bottom of the series is Glauberman's character `Λ(θ)`. -/
theorem glaubermanStage_zero (θ : FixedPoints.subgroup S Γ → k) :
    s.glaubermanStage θ 0 = s.glaubermanLift θ :=
  (rfl)

/-- The stage at the top of the series is `θ`, extended by zero to `Γ`. -/
theorem glaubermanStage_last (θ : FixedPoints.subgroup S Γ → k) :
    s.glaubermanStage θ (Fin.last s.length) =
      Function.extend (fun x : FixedPoints.subgroup S Γ ↦ (x : Γ)) θ 0 :=
  Fin.reverseInduction_last

/-- The stage at `S_i` is the step from `S_{i+1}` to `S_i` applied to the stage at `S_{i+1}`. -/
@[simp]
theorem glaubermanStage_castSucc (θ : FixedPoints.subgroup S Γ → k) (i : Fin s.length) :
    s.glaubermanStage θ i.castSucc =
      glaubermanStep (s i.castSucc) (s i.succ) (s.glaubermanStage θ i.succ) :=
  Fin.reverseInduction_castSucc i

/-- The fixed subgroup of the top of a composition series is `C_Γ(S)`. -/
private theorem fixedPoints_subgroup_apply_last :
    FixedPoints.subgroup (s (Fin.last s.length)) Γ = FixedPoints.subgroup S Γ := by
  rw [s.apply_last, FixedPoints.subgroup_top]

/-- The fixed subgroup of the bottom of a composition series is `Γ`. -/
private theorem fixedPoints_subgroup_apply_zero :
    FixedPoints.subgroup (s 0) Γ = ⊤ := by
  rw [s.apply_zero, FixedPoints.subgroup_bot]

/-- The stage at the top of the series restricts to `θ` on `C_Γ(S)`. -/
@[simp]
theorem glaubermanStage_last_apply (θ : FixedPoints.subgroup S Γ → k)
    (x : FixedPoints.subgroup S Γ) : s.glaubermanStage θ (Fin.last s.length) x = θ x := by
  rw [glaubermanStage_last]
  exact Subtype.val_injective.extend_apply _ _ x

/-- The stage at the top of the series vanishes off `C_Γ(S)`. -/
theorem glaubermanStage_last_apply_of_notMem (θ : FixedPoints.subgroup S Γ → k) {x : Γ}
    (hx : x ∉ FixedPoints.subgroup S Γ) : s.glaubermanStage θ (Fin.last s.length) x = 0 := by
  rw [glaubermanStage_last]
  exact Function.extend_apply' _ _ _ fun ⟨y, hy⟩ ↦ hx (hy ▸ y.property)

/-- Every stage vanishes off its subgroup: the stage at `S_i` is zero off `C_Γ(S_i)`. -/
theorem glaubermanStage_apply_of_notMem (θ : FixedPoints.subgroup S Γ → k)
    (i : Fin (s.length + 1)) {x : Γ} (hx : x ∉ FixedPoints.subgroup (s i) Γ) :
    s.glaubermanStage θ i x = 0 := by
  induction i using Fin.lastCases with
  | last =>
    rw [s.fixedPoints_subgroup_apply_last] at hx
    exact s.glaubermanStage_last_apply_of_notMem θ hx
  | cast i =>
    rw [glaubermanStage_castSucc]
    exact glaubermanStep_apply_of_notMem_fixedPoints (s.step i).lt.le _ hx

/-- Two stages at `S_i` are equal as soon as they agree on `C_Γ(S_i)`, since both vanish off
it. -/
theorem glaubermanStage_eq_of_eqOn {θ η : FixedPoints.subgroup S Γ → k} {i : Fin (s.length + 1)}
    (h : Set.EqOn (s.glaubermanStage θ i) (s.glaubermanStage η i) (FixedPoints.subgroup (s i) Γ)) :
    s.glaubermanStage θ i = s.glaubermanStage η i := by
  funext x
  by_cases hx : x ∈ FixedPoints.subgroup (s i) Γ
  · exact h hx
  · rw [s.glaubermanStage_apply_of_notMem θ i hx, s.glaubermanStage_apply_of_notMem η i hx]

end GroupCompositionSeries

variable [IsAlgClosed k] [CharZero k] [Finite Γ]

/-- **One step is invariant and irreducible.** If `T ⧸ U` is cyclic and `T` has order coprime to
`|Γ|`, and the restriction of `μ` to `C_Γ(T)` is an irreducible character, then
`glaubermanStep U T μ` restricts to a `T ⧸ U`-invariant irreducible character of the fixed subgroup
of `U`, viewed as a subgroup of `T` (this is `C_Γ(U)` when `U ≤ T`). -/
theorem restrict_glaubermanStep_mem_invariantIrreducibleCharacters {U T : Subgroup S} [Finite T]
    [(U.subgroupOf T).Normal] [IsCyclic (T ⧸ U.subgroupOf T)]
    (hcop : (Nat.card Γ).Coprime (Nat.card T)) {μ : Γ → k}
    (hμ : (fun x : FixedPoints.subgroup T Γ ↦ μ x) ∈
      irreducibleCharacters k (FixedPoints.subgroup T Γ)) :
    (fun x : FixedPoints.subgroup (U.subgroupOf T) Γ ↦ glaubermanStep U T μ x) ∈
      invariantIrreducibleCharacters k (T ⧸ U.subgroupOf T)
        (FixedPoints.subgroup (U.subgroupOf T) Γ) := by
  simp only [glaubermanStep_apply_coe]
  exact cyclicCorrespondentInv_mem_invariantIrreducibleCharacters
    (FixedPoints.coprime_natCard_quotient hcop)
    (Subgroup.restrict_quotientFixedPoints_mem_irreducibleCharacters U T hμ)

/-- **The cyclic correspondent of a step is its input**: under the hypotheses of
`TauCeti.restrict_glaubermanStep_mem_invariantIrreducibleCharacters`, the cyclic correspondent, for
`T ⧸ U`, of the restriction of `glaubermanStep U T μ` is the restriction of `μ`. -/
theorem cyclicCorrespondent_restrict_glaubermanStep {U T : Subgroup S} [Finite T]
    [(U.subgroupOf T).Normal] [IsCyclic (T ⧸ U.subgroupOf T)]
    (hcop : (Nat.card Γ).Coprime (Nat.card T)) {μ : Γ → k}
    (hμ : (fun x : FixedPoints.subgroup T Γ ↦ μ x) ∈
      irreducibleCharacters k (FixedPoints.subgroup T Γ)) :
    cyclicCorrespondent (T ⧸ U.subgroupOf T)
        (fun x : FixedPoints.subgroup (U.subgroupOf T) Γ ↦ glaubermanStep U T μ x) =
      fun t : FixedPoints.subgroup (T ⧸ U.subgroupOf T)
        (FixedPoints.subgroup (U.subgroupOf T) Γ) ↦
          μ ((t : FixedPoints.subgroup (U.subgroupOf T) Γ) : Γ) := by
  simp only [glaubermanStep_apply_coe]
  exact cyclicCorrespondent_cyclicCorrespondentInv (FixedPoints.coprime_natCard_quotient hcop)
    (Subgroup.restrict_quotientFixedPoints_mem_irreducibleCharacters U T hμ)

/-- **One step preserves irreducibility.** If `T ⧸ U` is cyclic and `T` has order coprime to
`|Γ|`, and the restriction of `μ` to `C_Γ(T)` is an irreducible character, then the restriction
of `glaubermanStep U T μ` to `C_Γ(U)` is an irreducible character. -/
theorem glaubermanStep_mem_irreducibleCharacters {U T : Subgroup S} [Finite T]
    [(U.subgroupOf T).Normal]
    [IsCyclic (T ⧸ U.subgroupOf T)] (hUT : U ≤ T) (hcop : (Nat.card Γ).Coprime (Nat.card T))
    {μ : Γ → k}
    (hμ : (fun x : FixedPoints.subgroup T Γ ↦ μ x) ∈
      irreducibleCharacters k (FixedPoints.subgroup T Γ)) :
    (fun x : FixedPoints.subgroup U Γ ↦ glaubermanStep U T μ x) ∈
      irreducibleCharacters k (FixedPoints.subgroup U Γ) := by
  rw [← restrict_mem_irreducibleCharacters_congr (FixedPoints.subgroup_subgroupOf hUT)]
  exact (mem_invariantIrreducibleCharacters_iff.1
    (restrict_glaubermanStep_mem_invariantIrreducibleCharacters hcop hμ)).1

/-- **One step is injective.** Two functions whose restrictions to `C_Γ(T)` are irreducible
characters, and whose steps agree on `C_Γ(U)`, agree on `C_Γ(T)`. -/
theorem eqOn_of_eqOn_glaubermanStep {U T : Subgroup S} [Finite T] [(U.subgroupOf T).Normal]
    [IsCyclic (T ⧸ U.subgroupOf T)] (hUT : U ≤ T) (hcop : (Nat.card Γ).Coprime (Nat.card T))
    {μ ν : Γ → k}
    (hμ : (fun x : FixedPoints.subgroup T Γ ↦ μ x) ∈
      irreducibleCharacters k (FixedPoints.subgroup T Γ))
    (hν : (fun x : FixedPoints.subgroup T Γ ↦ ν x) ∈
      irreducibleCharacters k (FixedPoints.subgroup T Γ))
    (h : Set.EqOn (glaubermanStep U T μ) (glaubermanStep U T ν) (FixedPoints.subgroup U Γ)) :
    Set.EqOn μ ν (FixedPoints.subgroup T Γ) := by
  have hcop' := FixedPoints.coprime_natCard_quotient (α := Γ) (H := U.subgroupOf T) hcop
  have heq := (cyclicCorrespondentInv_bijOn hcop').injOn
    (Subgroup.restrict_quotientFixedPoints_mem_irreducibleCharacters U T hμ)
    (Subgroup.restrict_quotientFixedPoints_mem_irreducibleCharacters U T hν) <| funext fun x ↦ by
      rw [← glaubermanStep_apply_coe, ← glaubermanStep_apply_coe]
      exact h (by rw [← FixedPoints.subgroup_subgroupOf hUT]; exact x.property)
  intro x hx
  simpa only [FixedPoints.coe_coe_subgroupQuotientEquiv_symm] using
    congrFun heq ((FixedPoints.subgroupQuotientEquiv (H := U.subgroupOf T) (α := Γ)).symm ⟨x, hx⟩)

namespace GroupCompositionSeries

variable [Finite S] (s : GroupCompositionSeries S) [Group.IsSolvable S]

/-- **Every stage is irreducible.** For `S` solvable of order coprime to `|Γ|` and an irreducible
character `θ` of `C_Γ(S)`, the stage `θ_i` of Glauberman's construction restricts to an
irreducible character of `C_Γ(S_i)`. -/
theorem glaubermanStage_mem_irreducibleCharacters (hcop : (Nat.card Γ).Coprime (Nat.card S))
    {θ : FixedPoints.subgroup S Γ → k}
    (hθ : θ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ)) (i : Fin (s.length + 1)) :
    (fun x : FixedPoints.subgroup (s i) Γ ↦ s.glaubermanStage θ i x) ∈
      irreducibleCharacters k (FixedPoints.subgroup (s i) Γ) := by
  induction i using Fin.reverseInduction with
  | last =>
    rw [restrict_mem_irreducibleCharacters_congr s.fixedPoints_subgroup_apply_last]
    simpa only [glaubermanStage_last_apply] using hθ
  | cast i ih =>
    have := s.isCyclic_quotient i
    rw [glaubermanStage_castSucc]
    exact glaubermanStep_mem_irreducibleCharacters (s.step i).lt.le
      (hcop.coprime_dvd_right (s i.succ).card_subgroup_dvd_card) ih

/-- **Glauberman's character `Λ(θ)` is irreducible** (Glauberman 1968, Definition (a), p. 1477):
for `S` solvable of order coprime to `|Γ|` and an irreducible character `θ` of `C_Γ(S)`, the
character `Λ(θ)` built along any composition series of `S` is an irreducible character of `Γ`. -/
theorem glaubermanLift_mem_irreducibleCharacters (hcop : (Nat.card Γ).Coprime (Nat.card S))
    {θ : FixedPoints.subgroup S Γ → k}
    (hθ : θ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ)) :
    s.glaubermanLift θ ∈ irreducibleCharacters k Γ := by
  have h := s.glaubermanStage_mem_irreducibleCharacters hcop hθ 0
  rw [restrict_mem_irreducibleCharacters_congr s.fixedPoints_subgroup_apply_zero] at h
  exact (topEquiv (G := Γ)).comp_mem_irreducibleCharacters_iff.1 h

/-- The restriction of a Glauberman lift to `C_Γ(S)` is afforded by a finite-dimensional
representation. -/
theorem exists_restrict_glaubermanLift_character (hcop : (Nat.card Γ).Coprime (Nat.card S))
    {θ : FixedPoints.subgroup S Γ → k}
    (hθ : θ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ)) :
    ∃ R : FDRep k (FixedPoints.subgroup S Γ),
      R.character = fun x : FixedPoints.subgroup S Γ ↦ s.glaubermanLift θ x := by
  obtain ⟨V, hV⟩ := irreducibleCharacters_subset_range
    (s.glaubermanLift_mem_irreducibleCharacters hcop hθ)
  refine ⟨(FixedPoints.subgroup S Γ).resFDRep V, ?_⟩
  funext x
  simpa only [Subgroup.resFDRep, FDRep.character_actionRes, Function.comp_apply,
    Subgroup.subtype_apply] using congrFun hV (x : Γ)

/-- **Glauberman's construction is injective** on the irreducible characters of `C_Γ(S)`, for `S`
solvable of order coprime to `|Γ|` and any composition series of `S`. -/
theorem glaubermanLift_injOn (hcop : (Nat.card Γ).Coprime (Nat.card S)) :
    Set.InjOn (s.glaubermanLift (k := k) (Γ := Γ))
      (irreducibleCharacters k (FixedPoints.subgroup S Γ)) := by
  intro θ hθ η hη h
  -- The stages of `θ` and `η` agree on `C_Γ(S_i)` for every `i`, by induction up the series.
  have key : ∀ i : Fin (s.length + 1), Set.EqOn (s.glaubermanStage θ i)
      (s.glaubermanStage η i) (FixedPoints.subgroup (s i) Γ) := by
    intro i
    induction i using Fin.induction with
    | zero => exact fun x _ ↦ congrFun h x
    | succ i ih =>
      have := s.isCyclic_quotient i
      rw [glaubermanStage_castSucc, glaubermanStage_castSucc] at ih
      exact eqOn_of_eqOn_glaubermanStep (s.step i).lt.le
        (hcop.coprime_dvd_right (s i.succ).card_subgroup_dvd_card)
        (s.glaubermanStage_mem_irreducibleCharacters hcop hθ i.succ)
        (s.glaubermanStage_mem_irreducibleCharacters hcop hη i.succ) ih
  funext x
  rw [← s.glaubermanStage_last_apply θ x, ← s.glaubermanStage_last_apply η x]
  exact key _ (by rw [s.fixedPoints_subgroup_apply_last]; exact x.property)

end GroupCompositionSeries

end TauCeti
