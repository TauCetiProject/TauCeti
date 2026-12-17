/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExponentialPolynomial.Restriction
public import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic

/-!
# Common weights of the positive factors

Commuting diagonalizable matrices have a spanning family of joint
eigenspaces. Only finitely many joint weights occur. Each weight space
is preserved by every operator commuting with all the matrices.
-/

public section

open Matrix Module TauCeti Set Filter

namespace TauCeti.ExponentialPolynomial

variable {V τ : Type*} [AddCommGroup V] [Module ℝ V]

private theorem span_eigenbasis {κ : Type*} {f : End ℝ V} (b : Basis κ ℝ V)
    {d : κ → ℝ} (hb : ∀ i, f (b i) = d i • b i) :
    (⨆ i, f.eigenspace (d i)) = ⊤ := by
  rw [← top_le_iff, ← b.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact (le_iSup (fun i ↦ f.eigenspace (d i)) i) (End.mem_eigenspace_iff.mpr (hb i))

private theorem exists_weight {W : τ → Submodule ℝ V} {f : End ℝ V} {d : τ → ℝ}
    (hs : (⨆ i, W i) = ⊤) (hd : ∀ i, W i ≤ f.eigenspace (d i))
    {v : V} {r : ℝ} (hv : v ≠ 0) (he : f v = r • v) :
    ∃ i, W i ≠ ⊥ ∧ d i = r := by
  by_contra! h
  have hle : ⊤ ≤ ⨆ j, ⨆ _ : j ≠ r, f.eigenspace j := by
    rw [← hs]
    refine iSup_le fun i ↦ ?_
    by_cases hi : W i = ⊥
    · rw [hi]
      exact bot_le
    exact (hd i).trans (le_iSup₂_of_le (d i) (h i hi) le_rfl)
  exact hv (Submodule.disjoint_def.mp (f.eigenspaces_iSupIndep r) v
    (End.mem_eigenspace_iff.mpr he) (hle Submodule.mem_top))

variable [FiniteDimensional ℝ V]

/-- A finite set of positive joint weights gives every eigenvalue of
each member of the family, including any family with infinitely many
operators. -/
theorem exists_finite_joint_weights {κ : Type*} (f : τ → End ℝ V)
    (hc : Pairwise fun i j ↦ Commute (f i) (f j))
    (hd : ∀ i, ∃ (b : Basis κ ℝ V) (d : κ → ℝ), (∀ k, 0 < d k) ∧
      ∀ k, f i (b k) = d k • b k) :
    ∃ S : Set (τ → ℝ), S.Finite ∧
      (∀ χ ∈ S, (⨅ i, (f i).eigenspace (χ i)) ≠ ⊥ ∧ ∀ i, 0 < χ i) ∧
      ∀ i (r : ℝ) (v : V), v ≠ 0 → f i v = r • v → ∃ χ ∈ S, χ i = r := by
  choose b d hd hb using hd
  have he (i : τ) := span_eigenbasis (b i) (hb i)
  have hdiag (i : τ) : (⨆ r, (f i).eigenspace r) = ⊤ := by
    rw [← top_le_iff, ← he i]
    exact iSup_le fun j ↦ le_iSup _ (d i j)
  let W := fun χ : τ → ℝ ↦ ⨅ i, (f i).eigenspace (χ i)
  have hw : (⨆ χ, W χ) = ⊤ :=
    iSup_iInf_eigenspace_eq_top_of_iSup_eigenspace_eq_top f hc hdiag
  refine ⟨{χ | W χ ≠ ⊥}, WellFoundedGT.finite_ne_bot_of_iSupIndep (iSupIndep_iInf_eigenspace f),
    fun χ hχ ↦ ⟨hχ, fun i ↦ ?_⟩, fun i r v hv h ↦ ?_⟩
  · obtain ⟨v, hv, hv'⟩ := (Submodule.ne_bot_iff (W χ)).mp hχ
    have h' := End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hv i)
    obtain ⟨j, _, hej⟩ := exists_weight (d := d i) (he i) (fun _ ↦ le_rfl) hv' h'
    exact hej ▸ hd i j
  · exact exists_weight (W := W) (f := f i) (d := fun χ ↦ χ i) hw
      (fun χ ↦ iInf_le (fun j ↦ (f j).eigenspace (χ j)) i) hv h

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ℝ} {R a s : ℝ → GeneralLinearGroup ι ℝ}

private theorem commute_mulVecLin {x y : GeneralLinearGroup ι ℝ} (h : Commute x y) :
    Commute x.val.mulVecLin y.val.mulVecLin :=
  (h.map (Units.coeHom _)).map (Matrix.toLinAlgEquiv' (n := ι) (R := ℝ))

omit [FiniteDimensional ℝ V] in
private theorem invariant_joint_eigenspace {f : τ → End ℝ V} {g : End ℝ V}
    (hc : ∀ i, Commute (f i) g) (χ : τ → ℝ) (v : V)
    (hv : v ∈ ⨅ i, (f i).eigenspace (χ i)) :
    g v ∈ ⨅ i, (f i).eigenspace (χ i) := by
  refine (Submodule.mem_iInf _).mpr fun i ↦ End.mem_eigenspace_iff.mpr ?_
  rw [← mul_apply_eq_comp, (hc i).eq, mul_apply_eq_comp,
    End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hv i), map_smul]

/-- Eventually every eigenvalue of a split factor is at least one,
provided the factors commute and centralize the polynomial path. -/
theorem eventually_eigenvalue_ge_one
    (hp : ∀ i j, OnTail T (fun t ↦ (R t).val i j))
    (h0 : R T = 1) (hprod : ∀ t ≥ T, R t = a t * s t)
    (hc : ∀ t ≥ T, ∃ K : Set (GeneralLinearGroup ι ℝ), IsCompact K ∧
      ∀ n : ℤ, a t ^ n ∈ K)
    (hd : ∀ t ≥ T, ∃ (b : Basis ι ℝ (ι → ℝ)) (d : ι → ℝ), (∀ i, 0 < d i) ∧
      ∀ i, (s t).val *ᵥ b i = d i • b i)
    (hs : ∀ t ≥ T, ∀ u ≥ T, Commute (s t) (s u))
    (hr : ∀ t ≥ T, ∀ u ≥ T, Commute (s t) (R u)) :
    ∀ᶠ t in atTop, ∀ (r : ℝ) (v : ι → ℝ), v ≠ 0 → (s t).val *ᵥ v = r • v → 1 ≤ r := by
  let f : Ici T → End ℝ (ι → ℝ) := fun t ↦ (s t).val.mulVecLin
  have hcomm : Pairwise fun i j ↦ Commute (f i) (f j) := fun i j _ ↦
    commute_mulVecLin (hs i i.property j j.property)
  obtain ⟨S, hfin, hS, he⟩ := exists_finite_joint_weights (κ := ι) f hcomm
    (fun t ↦ hd t t.property)
  let w := fun (χ : Ici T → ℝ) (t : ℝ) ↦ if ht : T ≤ t then χ ⟨t, ht⟩ else 1
  have hbound (χ : Ici T → ℝ) (hχ : χ ∈ S) : ∀ᶠ t in atTop, 1 ≤ w χ t := by
    let W := ⨅ i, (f i).eigenspace (χ i)
    refine eventually_weight_ge_one hp h0 hprod hc (fun t ht ↦ hr t ht t ht) W (hS χ hχ).1
      _ ?_ ?_ ?_
    · intro t ht
      exact invariant_joint_eigenspace
        (f := f) (g := (R t).val.mulVecLin)
        (fun i ↦ commute_mulVecLin (hr i i.property t ht)) χ
    · intro t ht v hv
      rw [show w χ t = χ ⟨t, ht⟩ from dite_eq_left ht]
      exact End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hv ⟨t, ht⟩)
    · intro t ht
      simpa [w, ht] using (hS χ hχ).2 ⟨t, ht⟩
  filter_upwards [eventually_ge_atTop T, (eventually_all_finite hfin).mpr hbound]
    with t ht hb r v hv hev
  obtain ⟨χ, hχ, h⟩ := he ⟨t, ht⟩ r v hv hev
  rw [← h]
  simpa [w, ht] using hb χ hχ

end TauCeti.ExponentialPolynomial
