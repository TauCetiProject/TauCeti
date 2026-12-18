/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CompositionSeries.Basic
public import TauCeti.GroupTheory.GroupAction.FixedPoints
public import TauCeti.RepresentationTheory.CharacterTable.Glauberman.Cyclic.Equivariance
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
* `TauCeti.GroupCompositionSeries.glaubermanStage_apply_of_notMem` and
  `TauCeti.GroupCompositionSeries.glaubermanStage_eq_of_eqOn`: each stage `θ_i` vanishes off
  `C_Γ(S_i)`, so stages are determined by their values on `C_Γ(S_i)`.
* `TauCeti.GroupCompositionSeries.glaubermanLift_injOn`: `Λ` is injective on the irreducible
  characters of `C_Γ(S)`.
* `TauCeti.GroupCompositionSeries.glaubermanStage_smul`: if every series term is normal in `S`,
  every stage is `S`-invariant (Glauberman 1968, Lemma 5, p. 1477).
* `TauCeti.GroupCompositionSeries.glaubermanLift_mem_invariantIrreducibleCharacters`: for such a
  series, `Λ` takes values in the `S`-invariant irreducible characters.

## References

* G. Glauberman, *Correspondences of characters for relatively prime operator groups*,
  Canad. J. Math. 20 (1968), 1465–1488, Definition (a) and Lemma 5, p. 1477.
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

/-- The restriction to `C_Γ(T)` of `μ`, read on the fixed points of `T ⧸ U` in `C_Γ(U)`, is an
irreducible character there when it is one of `C_Γ(T)`. -/
private theorem restrict_quotientFixedPoints_mem_irreducibleCharacters (U T : Subgroup S)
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
  simp only [glaubermanStep_apply_coe]
  exact (mem_invariantIrreducibleCharacters_iff.1
    (cyclicCorrespondentInv_mem_invariantIrreducibleCharacters
      (FixedPoints.coprime_natCard_quotient hcop)
      (restrict_quotientFixedPoints_mem_irreducibleCharacters U T hμ))).1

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
    (restrict_quotientFixedPoints_mem_irreducibleCharacters U T hμ)
    (restrict_quotientFixedPoints_mem_irreducibleCharacters U T hν) <| funext fun x ↦ by
      rw [← glaubermanStep_apply_coe, ← glaubermanStep_apply_coe]
      exact h (by rw [← FixedPoints.subgroup_subgroupOf hUT]; exact x.property)
  intro x hx
  simpa only [← FixedPoints.coe_subgroupQuotientEquiv, MulEquiv.apply_symm_apply] using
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

section NormalStep

variable {U T : Subgroup S} [U.Normal] [T.Normal]
  [Finite T] [IsCyclic (T ⧸ U.subgroupOf T)]

private theorem glaubermanStep_smul_of_compatible (hUT : U ≤ T)
    (hcop : (Nat.card Γ).Coprime (Nat.card T)) {μ : Γ → k}
    (hμ : (fun x : FixedPoints.subgroup T Γ ↦ μ x) ∈
      irreducibleCharacters k (FixedPoints.subgroup T Γ))
    (hinv : ∀ b : S, ∀ x ∈ FixedPoints.subgroup T Γ, μ (b • x) = μ x)
    (b : S)
    (β : FixedPoints.subgroup (U.subgroupOf T) Γ ≃*
      FixedPoints.subgroup (U.subgroupOf T) Γ)
    (hβ : ∀ y, (β y : Γ) = b • (y : Γ))
    (γ : T ⧸ U.subgroupOf T ≃* T ⧸ U.subgroupOf T)
    (hc : ∀ a : T ⧸ U.subgroupOf T,
      ((MulDistribMulAction.toMulAut _ (FixedPoints.subgroup (U.subgroupOf T) Γ)) a).trans β =
        β.trans ((MulDistribMulAction.toMulAut _ (FixedPoints.subgroup (U.subgroupOf T) Γ)) (γ a)))
    (x : Γ) : glaubermanStep U T μ (b • x) = glaubermanStep U T μ x := by
  let N := U.subgroupOf T
  let eT := FixedPoints.subgroupQuotientEquiv (H := N) (α := Γ)
  let δ := eT.trans ((MulDistribMulAction.toMulAut S (FixedPoints.subgroup T Γ) b).trans eT.symm)
  have heTinv (t : FixedPoints.subgroup T Γ) :
      ((eT.symm t : FixedPoints.subgroup N Γ) : Γ) = t := by
    simpa only [eT, FixedPoints.coe_subgroupQuotientEquiv] using
      congrArg (fun y : FixedPoints.subgroup T Γ => (y : Γ)) (eT.apply_symm_apply t)
  have hδ (t : FixedPoints.subgroup (T ⧸ N) (FixedPoints.subgroup N Γ)) :
      (δ t : FixedPoints.subgroup N Γ) = β (t : FixedPoints.subgroup N Γ) := by
    apply Subtype.ext
    simp [δ, heTinv, hβ, eT]
  have hη := restrict_quotientFixedPoints_mem_irreducibleCharacters U T hμ
  have hηinv : (fun t : FixedPoints.subgroup (T ⧸ N) (FixedPoints.subgroup N Γ) =>
      μ ((δ.symm t : FixedPoints.subgroup N Γ) : Γ)) =
      (fun t : FixedPoints.subgroup (T ⧸ N) (FixedPoints.subgroup N Γ) =>
        μ ((t : FixedPoints.subgroup N Γ) : Γ)) := by
    funext t
    have h := hinv b _ (eT (δ.symm t)).property
    simp only [eT, FixedPoints.coe_subgroupQuotientEquiv] at h
    rw [← hβ, ← hδ, δ.apply_symm_apply] at h
    exact h.symm
  have heq := cyclicCorrespondentInv_comp_mulEquiv_symm
    (FixedPoints.coprime_natCard_quotient (H := N) hcop) β γ hc δ hδ hη
  simp only [Function.comp_def] at heq
  rw [hηinv] at heq
  by_cases hx : x ∈ FixedPoints.subgroup N Γ
  · have h := congrFun heq (β ⟨x, hx⟩)
    simp only [MulEquiv.symm_apply_apply] at h
    rw [← glaubermanStep_apply_coe U T μ (β ⟨x, hx⟩),
      ← glaubermanStep_apply_coe U T μ ⟨x, hx⟩] at h
    simpa only [hβ] using h
  · have hbx : b • x ∉ FixedPoints.subgroup N Γ := by
      intro h
      have h' : b • x ∈ FixedPoints.subgroup U Γ := by
        rwa [FixedPoints.subgroup_subgroupOf hUT] at h
      have h'' := smul_mem_fixedPoints_of_normal (H := U) b⁻¹ h'
      apply hx
      rw [FixedPoints.subgroup_subgroupOf hUT]
      simpa using h''
    rw [glaubermanStep_apply_of_notMem U T μ hx,
      glaubermanStep_apply_of_notMem U T μ hbx]

/-- A cyclic step between two ambient-normal subgroups preserves ambient invariance on
irreducible characters. Invariance is stated on the original group, so it also includes the
zero extension outside the lower fixed subgroup. -/
theorem glaubermanStep_smul (hUT : U ≤ T)
    (hcop : (Nat.card Γ).Coprime (Nat.card T)) {μ : Γ → k}
    (hμ : (fun x : FixedPoints.subgroup T Γ ↦ μ x) ∈
      irreducibleCharacters k (FixedPoints.subgroup T Γ))
    (hinv : ∀ b : S, ∀ x ∈ FixedPoints.subgroup T Γ, μ (b • x) = μ x)
    (b : S) (x : Γ) : glaubermanStep U T μ (b • x) = glaubermanStep U T μ x := by
  let N := U.subgroupOf T
  let eU := MulEquiv.subgroupCongr (FixedPoints.subgroup_subgroupOf (α := Γ) hUT)
  let β := eU.trans ((MulDistribMulAction.toMulAut S (FixedPoints.subgroup U Γ) b).trans eU.symm)
  let γT : T ≃* T := MulAut.conjNormal b
  have hN : N.map γT.toMonoidHom = N := by
    ext t
    simp only [Subgroup.mem_map_equiv]
    simp only [N, γT, Subgroup.mem_subgroupOf, MulAut.conjNormal_symm_apply]
    exact ⟨fun ht => by simpa [mul_assoc] using (inferInstance : U.Normal).conj_mem _ ht b,
      fun ht => (inferInstance : U.Normal).conj_mem' _ ht b⟩
  let γ := QuotientGroup.congr N N γT hN
  have hβ (y : FixedPoints.subgroup N Γ) : (β y : Γ) = b • (y : Γ) := by
    simp [β, eU]
  have hc : ∀ a : T ⧸ N,
      ((MulDistribMulAction.toMulAut (T ⧸ N) (FixedPoints.subgroup N Γ)) a).trans β =
        β.trans ((MulDistribMulAction.toMulAut (T ⧸ N) (FixedPoints.subgroup N Γ)) (γ a)) := by
    intro a
    induction a using QuotientGroup.induction_on with
    | H t =>
      have hγt : γ (QuotientGroup.mk t) = QuotientGroup.mk (γT t) :=
        QuotientGroup.congr_mk N N γT hN t
      rw [hγt]
      ext y
      simp [MulDistribMulAction.toMulEquiv, γT, hβ,
        Subgroup.smul_def, mul_smul]
  exact glaubermanStep_smul_of_compatible hUT hcop hμ hinv b β hβ γ hc x

end NormalStep

namespace GroupCompositionSeries

variable [Finite S] [Group.IsSolvable S] (s : GroupCompositionSeries S)

/-- If every term of a composition series is normal in the acting group, every stage of
Glauberman's construction is invariant under that group (Glauberman 1968, Lemma 5, p. 1477).
This includes the zero extension off the fixed subgroup of the corresponding term. -/
theorem glaubermanStage_smul (hnormal : ∀ i, (s i).Normal)
    (hcop : (Nat.card Γ).Coprime (Nat.card S))
    {θ : FixedPoints.subgroup S Γ → k}
    (hθ : θ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ))
    (i : Fin (s.length + 1)) (b : S) (x : Γ) :
    s.glaubermanStage θ i (b • x) = s.glaubermanStage θ i x := by
  induction i using Fin.reverseInduction generalizing b x with
  | last =>
    by_cases hx : x ∈ FixedPoints.subgroup S Γ
    · rw [(FixedPoints.mem_subgroup S Γ x).1 hx b]
    · have hbx : b • x ∉ FixedPoints.subgroup S Γ := by
        intro h
        apply hx
        have heq := (FixedPoints.mem_subgroup S Γ _).1 h b⁻¹
        simp only [inv_smul_smul] at heq
        exact heq ▸ h
      rw [s.glaubermanStage_last_apply_of_notMem θ hx,
        s.glaubermanStage_last_apply_of_notMem θ hbx]
  | cast i ih =>
    have := hnormal i.castSucc
    have := hnormal i.succ
    have := s.isCyclic_quotient i
    rw [glaubermanStage_castSucc]
    exact glaubermanStep_smul (s.step i).lt.le
      (hcop.coprime_dvd_right (s i.succ).card_subgroup_dvd_card)
      (s.glaubermanStage_mem_irreducibleCharacters hcop hθ i.succ)
      (fun c y _ => ih c y) b x

/-- For a composition series all of whose terms are ambient-normal, Glauberman's lift is an
invariant irreducible character, rather than merely an irreducible character. -/
theorem glaubermanLift_mem_invariantIrreducibleCharacters (hnormal : ∀ i, (s i).Normal)
    (hcop : (Nat.card Γ).Coprime (Nat.card S))
    {θ : FixedPoints.subgroup S Γ → k}
    (hθ : θ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ)) :
    s.glaubermanLift θ ∈ invariantIrreducibleCharacters k S Γ := by
  refine mem_invariantIrreducibleCharacters_iff.2
    ⟨s.glaubermanLift_mem_irreducibleCharacters hcop hθ, ?_⟩
  exact s.glaubermanStage_smul hnormal hcop hθ 0

end GroupCompositionSeries

end TauCeti
