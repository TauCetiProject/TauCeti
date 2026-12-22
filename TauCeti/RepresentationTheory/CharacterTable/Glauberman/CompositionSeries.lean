/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CompositionSeries.Basic
public import TauCeti.GroupTheory.GroupAction.FixedPoints
public import TauCeti.RepresentationTheory.CharacterTable.Glauberman.Cyclic.Correspondence
import TauCeti.RepresentationTheory.CharacterTable.Glauberman.Cyclic.Equivariance
import TauCeti.GroupTheory.GroupAction.ConjAct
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
* `TauCeti.GroupCompositionSeries.glaubermanLift_bijOn`: for such a series, `Λ` is a bijection
  from the irreducible characters of `C_Γ(S)` onto the `S`-invariant irreducible characters of
  `Γ` (Glauberman 1968, Lemma 5, p. 1477), so both sets have the same cardinality.
* `TauCeti.glaubermanStep_comp_inv_smul` and `TauCeti.exists_eqOn_glaubermanStep`: a cyclic step
  between ambient-normal subgroups `U ≤ T`, with `|T|` coprime to `|Γ|`, commutes with the ambient
  action on inputs restricting to irreducible characters of `C_Γ(T)`, and is onto the
  ambient-invariant irreducible characters of `C_Γ(U)`.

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

/-- The step only reads its argument on `C_Γ(T)`: two functions agreeing there have the same
step. -/
theorem _root_.Subgroup.glaubermanStep_congr (U T : Subgroup S) [(U.subgroupOf T).Normal]
    {μ ν : Γ → k} (h : Set.EqOn μ ν (FixedPoints.subgroup T Γ)) :
    glaubermanStep U T μ = glaubermanStep U T ν := by
  rw [glaubermanStep, glaubermanStep]
  congr 2
  funext t
  exact h <| by
    simpa only [FixedPoints.coe_subgroupQuotientEquiv, SetLike.mem_coe] using
      (FixedPoints.subgroupQuotientEquiv (H := U.subgroupOf T) t).property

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
      (Subgroup.restrict_quotientFixedPoints_mem_irreducibleCharacters U T hμ))).1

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

private theorem glaubermanStep_comp_inv_smul_of_compatible (hUT : U ≤ T)
    (hcop : (Nat.card Γ).Coprime (Nat.card T)) {μ : Γ → k}
    (hμ : (fun x : FixedPoints.subgroup T Γ ↦ μ x) ∈
      irreducibleCharacters k (FixedPoints.subgroup T Γ))
    (b : S)
    (β : FixedPoints.subgroup (U.subgroupOf T) Γ ≃*
      FixedPoints.subgroup (U.subgroupOf T) Γ)
    (hβ : ∀ y, (β y : Γ) = b • (y : Γ))
    (γ : T ⧸ U.subgroupOf T ≃* T ⧸ U.subgroupOf T)
    (hc : ∀ a : T ⧸ U.subgroupOf T,
      ((MulDistribMulAction.toMulAut _ (FixedPoints.subgroup (U.subgroupOf T) Γ)) a).trans β =
        β.trans ((MulDistribMulAction.toMulAut _ (FixedPoints.subgroup (U.subgroupOf T) Γ)) (γ a)))
    (x : Γ) :
    glaubermanStep U T (fun y ↦ μ (b⁻¹ • y)) x = glaubermanStep U T μ (b⁻¹ • x) := by
  let N := U.subgroupOf T
  let eT := FixedPoints.subgroupQuotientEquiv (H := N) (α := Γ)
  let δ := (MulAut.congr eT).symm (MulDistribMulAction.toMulAut S (FixedPoints.subgroup T Γ) b)
  have hδ (t : FixedPoints.subgroup (T ⧸ N) (FixedPoints.subgroup N Γ)) :
      (δ t : FixedPoints.subgroup N Γ) = β (t : FixedPoints.subgroup N Γ) := by
    apply Subtype.ext
    simp [δ, hβ, eT]
  have hβsymm (y : FixedPoints.subgroup N Γ) : (β.symm y : Γ) = b⁻¹ • (y : Γ) := by
    rw [eq_inv_smul_iff, ← hβ, β.apply_symm_apply]
  have hδsymm (t : FixedPoints.subgroup (T ⧸ N) (FixedPoints.subgroup N Γ)) :
      ((δ.symm t : FixedPoints.subgroup N Γ) : Γ) = b⁻¹ • ((t : FixedPoints.subgroup N Γ) : Γ) := by
    rw [← hβsymm]
    congr 1
    rw [MulEquiv.eq_symm_apply, ← hδ, δ.apply_symm_apply]
  have heq := cyclicCorrespondentInv_comp_mulEquiv_symm
    (FixedPoints.coprime_natCard_quotient (H := N) hcop) β γ hc δ hδ
    (restrict_quotientFixedPoints_mem_irreducibleCharacters U T hμ)
  simp only [Function.comp_def, hδsymm] at heq
  by_cases hx : x ∈ FixedPoints.subgroup N Γ
  · have hbx : b⁻¹ • x ∈ FixedPoints.subgroup N Γ := by
      rw [FixedPoints.subgroup_subgroupOf hUT] at hx ⊢
      simpa only [FixedPoints.smul_mem_subgroup_iff_of_normal] using hx
    have hsymm : β.symm ⟨x, hx⟩ = ⟨b⁻¹ • x, hbx⟩ := Subtype.ext (hβsymm _)
    rw [glaubermanStep_apply_coe U T _ ⟨x, hx⟩, glaubermanStep_apply_coe U T μ ⟨b⁻¹ • x, hbx⟩,
      ← hsymm]
    exact congrFun heq ⟨x, hx⟩
  · have hbx : b⁻¹ • x ∉ FixedPoints.subgroup N Γ := by
      rw [FixedPoints.subgroup_subgroupOf hUT] at hx ⊢
      simpa only [FixedPoints.smul_mem_subgroup_iff_of_normal] using hx
    rw [glaubermanStep_apply_of_notMem U T _ hx, glaubermanStep_apply_of_notMem U T μ hbx]

/-- **One step commutes with the ambient action** (the step form of Glauberman's Lemma 4): for
a cyclic step `U ≤ T` between ambient-normal subgroups with `|T|` coprime to `|Γ|`, and `μ`
restricting to an irreducible character of `C_Γ(T)`, twisting `μ` by `b` twists the step by `b`. -/
theorem glaubermanStep_comp_inv_smul (hUT : U ≤ T)
    (hcop : (Nat.card Γ).Coprime (Nat.card T)) {μ : Γ → k}
    (hμ : (fun x : FixedPoints.subgroup T Γ ↦ μ x) ∈
      irreducibleCharacters k (FixedPoints.subgroup T Γ))
    (b : S) (x : Γ) :
    glaubermanStep U T (fun y ↦ μ (b⁻¹ • y)) x = glaubermanStep U T μ (b⁻¹ • x) := by
  let N := U.subgroupOf T
  let eU := MulEquiv.subgroupCongr (FixedPoints.subgroup_subgroupOf (α := Γ) hUT)
  let β := (MulAut.congr eU).symm (MulDistribMulAction.toMulAut S (FixedPoints.subgroup U Γ) b)
  let γT : T ≃* T := MulAut.conjNormal b
  have hN : N.map (γT : T →* T) = N :=
    Subgroup.map_conjNormal_subgroupOf b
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
  exact glaubermanStep_comp_inv_smul_of_compatible hUT hcop hμ b β hβ γ hc x

/-- A cyclic step between two ambient-normal subgroups preserves ambient invariance on
irreducible characters. Invariance is stated on the original group, so it also includes the
zero extension outside the lower fixed subgroup. -/
theorem glaubermanStep_smul (hUT : U ≤ T)
    (hcop : (Nat.card Γ).Coprime (Nat.card T)) {μ : Γ → k}
    (hμ : (fun x : FixedPoints.subgroup T Γ ↦ μ x) ∈
      irreducibleCharacters k (FixedPoints.subgroup T Γ))
    (b : S) (hinv : ∀ x ∈ FixedPoints.subgroup T Γ, μ (b • x) = μ x)
    (x : Γ) : glaubermanStep U T μ (b • x) = glaubermanStep U T μ x := by
  have h := glaubermanStep_comp_inv_smul hUT hcop hμ b⁻¹ x
  simp only [inv_inv] at h
  rw [← h, glaubermanStep_congr U T fun y hy ↦ hinv y hy]

/-- **One step is onto the ambient-invariant characters.** For a cyclic step `U ≤ T` between
ambient-normal subgroups, every function whose restriction to `C_Γ(U)` is an `S`-invariant
irreducible character agrees on `C_Γ(U)` with the step of a function whose restriction to
`C_Γ(T)` is an `S`-invariant irreducible character. -/
theorem exists_eqOn_glaubermanStep (hUT : U ≤ T)
    (hcop : (Nat.card Γ).Coprime (Nat.card T)) {μ : Γ → k}
    (hμ : (fun x : FixedPoints.subgroup U Γ ↦ μ x) ∈
      irreducibleCharacters k (FixedPoints.subgroup U Γ))
    (hinv : ∀ (b : S), ∀ x ∈ FixedPoints.subgroup U Γ, μ (b • x) = μ x) :
    ∃ ν : Γ → k, (fun x : FixedPoints.subgroup T Γ ↦ ν x) ∈
        irreducibleCharacters k (FixedPoints.subgroup T Γ) ∧
      (∀ (b : S), ∀ x ∈ FixedPoints.subgroup T Γ, ν (b • x) = ν x) ∧
      Set.EqOn (glaubermanStep U T ν) μ (FixedPoints.subgroup U Γ) := by
  let N := U.subgroupOf T
  have hNU : FixedPoints.subgroup N Γ = FixedPoints.subgroup U Γ :=
    FixedPoints.subgroup_subgroupOf hUT
  have hcop' := FixedPoints.coprime_natCard_quotient (α := Γ) (H := N) hcop
  -- The restriction of `μ` to `C_Γ(U)` is a `T ⧸ U`-invariant irreducible character.
  have hχ : (fun y : FixedPoints.subgroup N Γ ↦ μ y) ∈
      invariantIrreducibleCharacters k (T ⧸ N) (FixedPoints.subgroup N Γ) := by
    refine mem_invariantIrreducibleCharacters_iff.2
      ⟨(restrict_mem_irreducibleCharacters_congr hNU).2 hμ, fun q y ↦ ?_⟩
    induction q using QuotientGroup.induction_on with
    | H t =>
      rw [quotient_smul_fixedPoints_subgroup, coe_smul_fixedPoints_subgroup, Subgroup.smul_def]
      exact hinv _ _ (hNU ▸ y.property)
  -- Its cyclic correspondent, extended by zero, is the required `ν`.
  let η := cyclicCorrespondent (T ⧸ N) fun y : FixedPoints.subgroup N Γ ↦ μ y
  have hη := cyclicCorrespondent_mem_irreducibleCharacters hcop' hχ
  let ν : Γ → k := Function.extend
    (fun t : FixedPoints.subgroup (T ⧸ N) (FixedPoints.subgroup N Γ) ↦
      ((t : FixedPoints.subgroup N Γ) : Γ)) η 0
  have hνη : (fun t : FixedPoints.subgroup (T ⧸ N) (FixedPoints.subgroup N Γ) ↦
      ν ((t : FixedPoints.subgroup N Γ) : Γ)) = η :=
    funext fun t ↦ (Subtype.val_injective.comp Subtype.val_injective).extend_apply _ _ t
  have hν : (fun x : FixedPoints.subgroup T Γ ↦ ν x) ∈
      irreducibleCharacters k (FixedPoints.subgroup T Γ) := by
    refine
      (FixedPoints.subgroupQuotientEquiv (H := N) (α := Γ)).comp_mem_irreducibleCharacters_iff.1 ?_
    simpa only [Function.comp_def, FixedPoints.coe_subgroupQuotientEquiv, hνη] using hη
  have hstep : Set.EqOn (glaubermanStep U T ν) μ (FixedPoints.subgroup U Γ) := by
    intro x hx
    rw [← hNU] at hx
    rw [glaubermanStep_apply_coe U T ν ⟨x, hx⟩, hνη,
      cyclicCorrespondentInv_cyclicCorrespondent hcop' hχ]
  refine ⟨ν, hν, fun b x hx ↦ ?_, hstep⟩
  -- Invariance of `ν`: its twist by `b⁻¹` has the same step, and steps are injective.
  have hν' : (fun x : FixedPoints.subgroup T Γ ↦ ν (b • x)) ∈
      irreducibleCharacters k (FixedPoints.subgroup T Γ) := by
    simpa only [Function.comp_def, MulDistribMulAction.toMulAut_apply,
      MulDistribMulAction.toMulEquiv_apply, coe_smul_fixedPoints_subgroup] using
      ((MulDistribMulAction.toMulAut S (FixedPoints.subgroup T Γ)) b
        ).comp_mem_irreducibleCharacters_iff.2 hν
  refine eqOn_of_eqOn_glaubermanStep (μ := fun y ↦ ν (b • y)) hUT hcop hν' hν (fun y hy ↦ ?_) hx
  have hby : b • y ∈ FixedPoints.subgroup U Γ := by
    simpa only [FixedPoints.smul_mem_subgroup_iff_of_normal, SetLike.mem_coe] using hy
  have h := glaubermanStep_comp_inv_smul hUT hcop hν b⁻¹ y
  simp only [inv_inv] at h
  rw [h, hstep hby, hstep hy, hinv b y hy]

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
        have hfixed := FixedPoints.smul_mem_subgroup_iff_of_normal
          (H := (⊤ : Subgroup S)) b x
        rw [FixedPoints.subgroup_top] at hfixed
        exact hfixed.not.2 hx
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
      b (fun y _ => ih b y) x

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

/-- **Every invariant character is reached at every stage.** If every series term is normal in
`S`, a function whose restriction to `C_Γ(S_i)` is an `S`-invariant irreducible character agrees
there with the stage `θ_i` of some irreducible character `θ` of `C_Γ(S)`. -/
private theorem exists_eqOn_glaubermanStage (hnormal : ∀ i, (s i).Normal)
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) (i : Fin (s.length + 1)) {μ : Γ → k}
    (hμ : (fun x : FixedPoints.subgroup (s i) Γ ↦ μ x) ∈
      irreducibleCharacters k (FixedPoints.subgroup (s i) Γ))
    (hinv : ∀ (b : S), ∀ x ∈ FixedPoints.subgroup (s i) Γ, μ (b • x) = μ x) :
    ∃ θ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ),
      Set.EqOn (s.glaubermanStage θ i) μ (FixedPoints.subgroup (s i) Γ) := by
  induction i using Fin.reverseInduction generalizing μ with
  | last =>
    refine ⟨fun x ↦ μ x, ?_, fun x hx ↦ ?_⟩
    · rwa [← restrict_mem_irreducibleCharacters_congr s.fixedPoints_subgroup_apply_last]
    · rw [s.fixedPoints_subgroup_apply_last] at hx
      exact s.glaubermanStage_last_apply _ ⟨x, hx⟩
  | cast i ih =>
    have := hnormal i.castSucc
    have := hnormal i.succ
    have := s.isCyclic_quotient i
    obtain ⟨ν, hν, hνinv, hstep⟩ := exists_eqOn_glaubermanStep (s.step i).lt.le
      (hcop.coprime_dvd_right (s i.succ).card_subgroup_dvd_card) hμ hinv
    obtain ⟨θ, hθ, hθν⟩ := ih hν hνinv
    refine ⟨θ, hθ, ?_⟩
    rw [glaubermanStage_castSucc, glaubermanStep_congr _ _ hθν]
    exact hstep

/-- **Glauberman's construction is onto the invariant characters** (Glauberman 1968, Lemma 5,
p. 1477): if every term of the composition series is normal in `S`, every `S`-invariant
irreducible character of `Γ` is `Λ(θ)` for an irreducible character `θ` of `C_Γ(S)`. -/
theorem glaubermanLift_surjOn (hnormal : ∀ i, (s i).Normal)
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) :
    Set.SurjOn (s.glaubermanLift (k := k) (Γ := Γ))
      (irreducibleCharacters k (FixedPoints.subgroup S Γ))
      (invariantIrreducibleCharacters k S Γ) := by
  intro χ hχ
  obtain ⟨hχirr, hχinv⟩ := mem_invariantIrreducibleCharacters_iff.1 hχ
  have hμ : (fun x : FixedPoints.subgroup (s 0) Γ ↦ χ x) ∈
      irreducibleCharacters k (FixedPoints.subgroup (s 0) Γ) := by
    rw [restrict_mem_irreducibleCharacters_congr s.fixedPoints_subgroup_apply_zero]
    exact (topEquiv (G := Γ)).comp_mem_irreducibleCharacters_iff.2 hχirr
  obtain ⟨θ, hθ, hθχ⟩ := s.exists_eqOn_glaubermanStage hnormal hcop 0 hμ fun b x _ ↦ hχinv b x
  refine ⟨θ, hθ, funext fun x ↦ hθχ ?_⟩
  rw [s.fixedPoints_subgroup_apply_zero]
  exact Subgroup.mem_top x

/-- **Glauberman's construction is a bijection** (Glauberman 1968, Lemma 5, p. 1477): if every
term of the composition series is normal in `S`, then `θ ↦ Λ(θ)` maps the irreducible characters
of `C_Γ(S)` bijectively onto the `S`-invariant irreducible characters of `Γ`. -/
theorem glaubermanLift_bijOn (hnormal : ∀ i, (s i).Normal)
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) :
    Set.BijOn (s.glaubermanLift (k := k) (Γ := Γ))
      (irreducibleCharacters k (FixedPoints.subgroup S Γ))
      (invariantIrreducibleCharacters k S Γ) :=
  ⟨fun _ hθ ↦ s.glaubermanLift_mem_invariantIrreducibleCharacters hnormal hcop hθ,
    s.glaubermanLift_injOn hcop, s.glaubermanLift_surjOn hnormal hcop⟩

/-- **Invariant characters are counted by `C_Γ(S)`** (Glauberman 1968, Lemma 5): if `S` has a
composition series all of whose terms are normal in `S`, then `S` fixes as many irreducible
characters of `Γ` as `C_Γ(S)` has irreducible characters. -/
theorem natCard_invariantIrreducibleCharacters_eq_natCard_irreducibleCharacters
    (hnormal : ∀ i, (s i).Normal) (hcop : (Nat.card Γ).Coprime (Nat.card S)) :
    Nat.card (invariantIrreducibleCharacters k S Γ) =
      Nat.card (irreducibleCharacters k (FixedPoints.subgroup S Γ)) :=
  (Nat.card_congr ((s.glaubermanLift_bijOn hnormal hcop).equiv _)).symm

end GroupCompositionSeries

end TauCeti
