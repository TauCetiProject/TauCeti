/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Seminorm
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.Centralizer
import TauCeti.LinearAlgebra.End.CyclicNorm

/-!
# Short generators of ramified algebraic modular forms

The difference by a right translation preserves pointwise integrality when the translation
respects the lattice at each point. A uniform squared-seminorm bound increases by at most
four per difference: the two evaluations are at different adelic points, but obey the same
bound. For commuting periodic translations the product of differences spans the simultaneous
cyclic norm kernels, giving short integral generators for the ramified subspace.

The ramification argument is that of `New.Data.isShort_ramifyingOp` and
`New.Data.span_isShort_ramifiedSourceForms_eq_top` in [grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ShortColumns.lean
-/

public section

noncomputable section

open NumberField LinearMap

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)
  {A W : Type*} [CommRing A] [AddCommGroup W] [Module A W]
  (ρ : Representation A (infiniteAdelicUnitaryGroup E s) W)
  {K : Subgroup (finiteAdelicUnitaryGroup E ι)} (χ : K →* A)

/-- A list of differences by right translations preserves pointwise lattice membership and
costs a factor of four per translation in each uniform squared-seminorm bound. No commutation
or period hypothesis is needed. The additive seminorms may measure conjugated values. -/
theorem list_prod_one_sub_centralizerAction_apply_bounds {J : Type*}
    (L : finiteAdelicUnitaryGroup E ι → AddSubgroup W) (p : J → AddGroupSeminorm W)
    (l : List (Subgroup.centralizer (K : Set (finiteAdelicUnitaryGroup E ι))))
    (hL : ∀ z ∈ l, ∀ g, L (g * z.val) ≤ L g)
    {B : ℝ} {f : V.algebraicModularFormsOfLevel ρ K χ}
    (hfL : ∀ g, f.val.val g ∈ L g) (hfB : ∀ j g, (p j (f.val.val g)) ^ 2 ≤ B) :
    letI := (V.algebraicModularFormsOfLevel ρ K χ).addCommGroup
    let F : Module.End A (V.algebraicModularFormsOfLevel ρ K χ) :=
      (l.map fun z ↦ (1 : Module.End A (V.algebraicModularFormsOfLevel ρ K χ)) -
        V.algebraicModularFormsOfLevelCentralizerAction ρ χ z).prod
    (∀ g, (F f).val.val g ∈ L g) ∧
      ∀ j g, (p j ((F f).val.val g)) ^ 2 ≤ 4 ^ l.length * B := by
  -- Supply the group instance through the two layers of submodule coercions.
  let _ := (V.algebraicModularFormsOfLevel ρ K χ).addCommGroup
  induction l with
  | nil => simpa using And.intro hfL hfB
  | cons z l ih =>
    obtain ⟨hI, hB⟩ := ih fun y hy ↦ hL y (List.mem_cons_of_mem _ hy)
    let F : Module.End A (V.algebraicModularFormsOfLevel ρ K χ) :=
      (l.map fun y ↦ (1 : Module.End A (V.algebraicModularFormsOfLevel ρ K χ)) -
        V.algebraicModularFormsOfLevelCentralizerAction ρ χ y).prod
    let v := F f
    simp only [List.map_cons, List.prod_cons, List.length_cons, mul_apply_eq_comp,
      LinearMap.sub_apply, one_apply_eq_self, Submodule.coe_sub, Pi.sub_apply,
      algebraicModularFormsOfLevelCentralizerAction_apply]
    constructor
    · intro g
      exact (L g).sub_mem (hI g) (hL z List.mem_cons_self g (hI (g * z.val)))
    · intro j g
      have htri := map_sub_le_add (p j) (v.val.val g) (v.val.val (g * z.val))
      calc
        _ ≤ (p j (v.val.val g) + p j (v.val.val (g * z.val))) ^ 2 :=
          pow_le_pow_left₀ (apply_nonneg (p j) _) htri _
        _ ≤ 2 * ((p j (v.val.val g)) ^ 2 + (p j (v.val.val (g * z.val))) ^ 2) := add_sq_le
        _ ≤ 2 * (4 ^ l.length * B + 4 ^ l.length * B) :=
          mul_le_mul_of_nonneg_left (add_le_add (hB j g) (hB j (g * z.val))) (by norm_num)
        _ = 4 ^ (l.length + 1) * B := by rw [pow_succ]; ring

/-- If short integral forms span the full trivial-character level space, the simultaneous
cyclic norm kernels of commuting right translations are spanned by short integral forms
with a squared bound enlarged by `4` per translation. The period is given by return to the
level, not by an order relation in the adelic group. -/
theorem span_short_eq_iInf_ker_sum_pow_centralizerAction {I J : Type*} [Fintype I]
    (z : I → Subgroup.centralizer (K : Set (finiteAdelicUnitaryGroup E ι)))
    (hz : ∀ i j, Commute (z i) (z j)) {n : ℕ} (hn : IsUnit (n : A))
    (hperiod : ∀ i, (z i).val ^ n ∈ K)
    (L : finiteAdelicUnitaryGroup E ι → AddSubgroup W) (p : J → AddGroupSeminorm W)
    (hL : ∀ i g, L (g * (z i).val) ≤ L g) {B : ℝ}
    (hspan : Submodule.span A {f : V.algebraicModularFormsOfLevel ρ K 1 |
      (∀ g, f.val.val g ∈ L g) ∧ ∀ j g, (p j (f.val.val g)) ^ 2 ≤ B} = ⊤) :
    let T := V.algebraicModularFormsOfLevelCentralizerAction ρ 1
    let R := ⨅ i, ker (∑ k ∈ Finset.range n, T (z i) ^ k)
    Submodule.span A {f | f ∈ R ∧ (∀ g, f.val.val g ∈ L g) ∧
      ∀ j g, (p j (f.val.val g)) ^ 2 ≤ 4 ^ Fintype.card I * B} = R := by
  classical
  dsimp only
  let _ := (V.algebraicModularFormsOfLevel ρ K (1 : K →* A)).addCommGroup
  let T := V.algebraicModularFormsOfLevelCentralizerAction ρ (1 : K →* A)
  let l := (Finset.univ : Finset I).toList
  let F : Module.End A (V.algebraicModularFormsOfLevel ρ K 1) :=
    (l.map fun i ↦ (1 : Module.End A (V.algebraicModularFormsOfLevel ρ K 1)) - T (z i)).prod
  have hpow (i : I) : T (z i) ^ n = 1 := by
    simpa [T] using V.algebraicModularFormsOfLevelCentralizerAction_pow_eq_smul ρ
      (1 : K →* A) (z i) (hperiod i)
  have hrange : range F = ⨅ i, ker (∑ k ∈ Finset.range n, T (z i) ^ k) := by
    simpa [l] using l.range_map_prod_one_sub_eq_iInf_ker_geom_sum (fun i ↦ T (z i))
      (fun _ ↦ n) (List.pairwise_of_forall fun i j ↦ (hz i j).map T)
      (fun _ _ ↦ hn) (fun i _ ↦ hpow i)
  rw [← hrange]
  refine le_antisymm (Submodule.span_le.mpr fun _ h ↦ h.1) ?_
  calc
    range F = (⊤ : Submodule A (V.algebraicModularFormsOfLevel ρ K 1)).map F :=
      (Submodule.map_top F).symm
    _ = Submodule.span A (F '' _) := by rw [← Submodule.map_span, hspan]
    _ ≤ _ := Submodule.span_mono ?_
  rintro _ ⟨f, hf, rfl⟩
  refine ⟨mem_range_self F f, ?_⟩
  have h := V.list_prod_one_sub_centralizerAction_apply_bounds ρ (1 : K →* A) L p (l.map z)
    (fun y hy g ↦ by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy; exact hL i g) hf.1 hf.2
  simpa [F, T, l, List.map_map, Function.comp_def] using h

end TauCeti.FramedHermitianSpace
