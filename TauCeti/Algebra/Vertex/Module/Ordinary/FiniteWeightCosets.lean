/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Copyright (c) 2026 Leonardo Rastelli and Fedor K. Popov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Leonardo Rastelli, Fedor K. Popov
-/
module

public import TauCeti.Algebra.Vertex.Module.Ordinary.WeightShift
public import TauCeti.Algebra.Vertex.Module.Cyclic
public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Generalized weights of finitely generated weak modules

The argument uses the actual maximal generalized eigenspaces of the conformal
operator. It follows Huang–Lepowsky–Zhang I, Proposition 2.19 and Remarks 2.20–2.21,
and adapts the weight blocks and homogeneous generators from Lean_VOA.
-/

public section

noncomputable section

open scoped VertexOperator
open Module

namespace TauCeti.FormalVertexAxioms.WeakModule

universe u v

variable {V : Type u} {M : Type v} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] {A : VertexOperatorAlgebraAxioms ℂ V} (B : A.WeakModule M)

/-- A homogeneous integer mode intertwines the shifted conformal operators. -/
theorem L_zero_sub_smul_ncoeff {d : ℤ} {a : V} (ha : a ∈ A.grading d) (n : ℤ) (h : ℂ) :
    (B.L 0 - (h + (d - n - 1 : ℤ)) • 1) * (B.field a)[[n]] =
      (B.field a)[[n]] * (B.L 0 - h • 1) := by
  ext x
  simp only [mul_apply_eq_comp, LinearMap.sub_apply,
    B.L_zero_ncoeff_field_apply_of_mem_grading ha, map_sub, map_smul,
    add_smul, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self]
  abel

/-- Every finite power of the shifted conformal operator intertwines the same mode. -/
theorem L_zero_sub_smul_pow_ncoeff {d : ℤ} {a : V} (ha : a ∈ A.grading d)
    (n : ℤ) (h : ℂ) (k : ℕ) :
    (B.L 0 - (h + (d - n - 1 : ℤ)) • 1) ^ k * (B.field a)[[n]] =
      (B.field a)[[n]] * (B.L 0 - h • 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_assoc, B.L_zero_sub_smul_ncoeff ha, ← mul_assoc, ih, mul_assoc, ← pow_succ]

/-- The mode preserves generalized-eigenspace depth, with the shifted weight. -/
theorem ncoeff_mem_genEigenspace_L_zero {d : ℤ} {a : V} (ha : a ∈ A.grading d) (n : ℤ)
    {h : ℂ} {k : ℕ∞} {x : M} (hx : x ∈ (B.L 0).genEigenspace h k) :
    ((B.field a)[[n]]) x ∈ (B.L 0).genEigenspace (h + (d - n - 1 : ℤ)) k := by
  obtain ⟨l, hl, hx⟩ := End.mem_genEigenspace.mp hx
  refine End.mem_genEigenspace.mpr ⟨l, hl, ?_⟩
  rw [LinearMap.mem_ker] at hx ⊢
  have hpow := LinearMap.congr_fun (B.L_zero_sub_smul_pow_ncoeff ha n h l) x
  simpa only [mul_apply_eq_comp, hx, map_zero] using hpow

/-- Sum the generalized weight spaces at depth `k` over a set of weights. -/
def generalizedWeightPart (s : Set ℂ) (k : ℕ∞) : Submodule ℂ M :=
  ⨆ h ∈ s, (B.L 0).genEigenspace h k

/-- A set closed under integer shifts gives a space stable under every state mode. -/
theorem isStable_generalizedWeightPart (s : Set ℂ)
    (hs : ∀ h ∈ s, ∀ z : ℤ, h + (z : ℂ) ∈ s) (k : ℕ∞) :
    B.IsStable (B.generalizedWeightPart s k) := by
  rw [B.isStable_iff]
  intro a n x hx
  have ha : a ∈ ⨆ d, A.grading d := by
    rw [A.isInternal_grading.submodule_iSup_eq_top]
    trivial
  refine Submodule.iSup_induction A.grading
    (motive := fun a => ((B.field a)[[n]]) x ∈ B.generalizedWeightPart s k) ha ?_ ?_ ?_
  · intro d a ha
    have hle : B.generalizedWeightPart s k ≤
        (B.generalizedWeightPart s k).comap ((B.field a)[[n]]) := by
      apply iSup_le
      intro h
      apply iSup_le
      intro hh y hy
      exact Submodule.mem_iSup_of_mem (h + (d - n - 1 : ℤ))
        (Submodule.mem_iSup_of_mem (hs h hh (d - n - 1))
          (B.ncoeff_mem_genEigenspace_L_zero ha n hy))
    exact hle hx
  · simp
  · intro a b ha hb
    simpa [map_add] using (B.generalizedWeightPart s k).add_mem ha hb

/-- The integer-translate block of a generalized weight. -/
def generalizedWeightCoset (h : ℂ) : Submodule ℂ M :=
  B.generalizedWeightPart (Set.range fun z : ℤ => h + (z : ℂ)) ⊤

/-- The maximal generalized weight spaces in an integer coset form a weak submodule. -/
theorem isStable_generalizedWeightCoset (h : ℂ) : B.IsStable (B.generalizedWeightCoset h) := by
  apply B.isStable_generalizedWeightPart
  rintro _ ⟨z, rfl⟩ w
  exact ⟨z + w, by push_cast; ring⟩

/-- A vector in a maximal generalized weight space generates a submodule in its coset. -/
theorem stableClosure_span_singleton_le_generalizedWeightCoset {h : ℂ} {x : M}
    (hx : x ∈ (B.L 0).maxGenEigenspace h) :
    B.stableClosure (Submodule.span ℂ {x}) ≤ B.generalizedWeightCoset h := by
  rw [B.stableClosure_span_singleton, Submodule.span_le]
  rintro _ ⟨⟨a, n⟩, rfl⟩
  exact (B.isStable_iff _).mp (B.isStable_generalizedWeightCoset h) a n x
    (Submodule.mem_iSup_of_mem h (Submodule.mem_iSup_of_mem ⟨0, by simp⟩ hx))

/-- An exhaustive generalized-weight decomposition splits a finite generating set into
a finite set of homogeneous generators. This applies at any exhaustive depth. -/
theorem exists_homogeneous_generators {k : ℕ∞} {S : Finset M}
    (hdecomp : ⨆ h : ℂ, (B.L 0).genEigenspace h k = ⊤)
    (hgen : B.stableClosure (Submodule.span ℂ (↑S : Set M)) = ⊤) :
    ∃ G : Finset (M × ℂ),
      (∀ p ∈ G, p.1 ∈ (B.L 0).genEigenspace p.2 k) ∧
      B.stableClosure (Submodule.span ℂ (Prod.fst '' (↑G : Set (M × ℂ)))) = ⊤ := by
  classical
  let W := fun h : ℂ => (B.L 0).genEigenspace h k
  have hsum (x : M) : ∃ (F : Finset ℂ) (w : ∀ h, W h), ∑ h ∈ F, (w h : M) = x := by
    have hx : x ∈ ⨆ h, W h := by rw [hdecomp]; trivial
    obtain ⟨F, hF⟩ := Submodule.mem_iSup_iff_exists_finset.mp hx
    obtain ⟨w, hw⟩ := (Submodule.mem_iSup_finset_iff_exists_sum W x).mp hF
    exact ⟨F, w, hw⟩
  choose F w hw using hsum
  let G := S.biUnion fun x => (F x).image fun h => ((w x h : M), h)
  refine ⟨G, ?_, ?_⟩
  · intro p hp
    obtain ⟨x, _, h, _, rfl⟩ := by
      simpa only [G, Finset.mem_biUnion, Finset.mem_image] using hp
    exact (w x h).property
  · apply top_unique
    rw [← hgen]
    apply B.stableClosure_mono
    refine Submodule.span_le.mpr (fun x hx => ?_)
    rw [← hw x]
    refine Submodule.sum_mem _ (fun h hh => Submodule.subset_span ?_)
    exact ⟨_, Finset.mem_biUnion.mpr
      ⟨x, hx, Finset.mem_image.mpr ⟨h, hh, rfl⟩⟩, rfl⟩

/-- The union of the integer translates of finitely many weight representatives. -/
def integerWeightCosets (F : Finset ℂ) : Set ℂ :=
  {h | ∃ r ∈ F, ∃ z : ℤ, h = r + (z : ℂ)}

/-- Every occupied generalized weight belongs to one of the generator cosets. -/
theorem exists_finiteWeightCosets {k : ℕ∞} {S : Finset M}
    (hdecomp : ⨆ h : ℂ, (B.L 0).genEigenspace h k = ⊤)
    (hgen : B.stableClosure (Submodule.span ℂ (↑S : Set M)) = ⊤) :
    ∃ F : Finset ℂ, ∀ h, (B.L 0).genEigenspace h k ≠ ⊥ → h ∈ integerWeightCosets F := by
  classical
  obtain ⟨G, hw, hG⟩ := B.exists_homogeneous_generators hdecomp hgen
  let F := G.image Prod.snd
  let s := integerWeightCosets F
  have hs : ∀ h ∈ s, ∀ z : ℤ, h + (z : ℂ) ∈ s := by
    rintro _ ⟨r, hr, i, rfl⟩ j
    exact ⟨r, hr, i + j, by push_cast; ring⟩
  have htop : B.generalizedWeightPart s k = ⊤ := by
    apply top_unique
    rw [← hG, B.stableClosure_le _ _ (B.isStable_generalizedWeightPart s hs k), Submodule.span_le]
    intro x hx
    obtain ⟨p, hp, rfl⟩ := hx
    exact Submodule.mem_iSup_of_mem p.2
      (Submodule.mem_iSup_of_mem ⟨p.2, Finset.mem_image.mpr ⟨p, hp, rfl⟩, 0, by simp⟩ (hw p hp))
  refine ⟨F, fun h hne => ?_⟩
  by_contra hn
  apply hne
  have hdis : Disjoint ({h} : Set ℂ) s := Set.disjoint_singleton_left.mpr hn
  have hi := ((B.L 0).independent_genEigenspace k).disjoint_biSup_biSup hdis
  change Disjoint (⨆ j ∈ ({h} : Set ℂ), (B.L 0).genEigenspace j k)
    (B.generalizedWeightPart s k) at hi
  simpa [htop] using hi

/-- For an ordinary module the same result controls its actual eigenspaces. -/
theorem IsOrdinary.exists_finiteWeightCosets {S : Finset M} (hB : B.IsOrdinary)
    (hgen : B.stableClosure (Submodule.span ℂ (↑S : Set M)) = ⊤) :
    ∃ F : Finset ℂ, ∀ h, B.weightSpace h ≠ ⊥ → h ∈ integerWeightCosets F := by
  have hd : ⨆ h : ℂ, (B.L 0).genEigenspace h 1 = ⊤ := by
    simpa only [B.weightSpace_def, End.eigenspace_def, End.genEigenspace_one] using
      hB.iSup_weightSpace_eq_top
  simpa only [B.weightSpace_def, End.eigenspace_def, End.genEigenspace_one] using
    B.exists_finiteWeightCosets hd hgen

section LowerBounds

variable (W : ℂ → Submodule ℂ M)

/-- Among finitely many integer cosets, lower truncation on each coset is equivalent
to a global real-part lower bound on occupied weights. -/
theorem weightCosets_lowerTruncated_iff {F : Finset ℂ}
    (hF : ∀ h, W h ≠ ⊥ → h ∈ integerWeightCosets F) :
    (∀ h : ℂ, ∃ n₀ : ℤ, ∀ n : ℤ, n < n₀ → W (h + (n : ℂ)) = ⊥) ↔
      ∃ b : ℝ, ∀ h, W h ≠ ⊥ → b ≤ h.re := by
  constructor
  · intro hcut
    choose lo hlo using hcut
    let bases : Set ℝ := (fun h : ℂ => h.re + (lo h : ℝ)) '' (↑F : Set ℂ)
    obtain ⟨b, hb⟩ : BddBelow bases := (F.finite_toSet.image _).bddBelow
    refine ⟨b, fun h hn => ?_⟩
    obtain ⟨r, hr, n, rfl⟩ := hF h hn
    have hnlo : lo r ≤ n := le_of_not_gt (fun hlt => hn (hlo r n hlt))
    have hbr : b ≤ r.re + (lo r : ℝ) := hb ⟨r, hr, rfl⟩
    exact hbr.trans (by simp only [Complex.add_re, Complex.intCast_re]; gcongr)
  · rintro ⟨b, hb⟩ h
    obtain ⟨n₀, hn₀⟩ := exists_int_le (b - h.re)
    refine ⟨n₀, fun n hn => by_contra (fun hne => ?_)⟩
    have hreal := hb (h + (n : ℂ)) hne
    simp only [Complex.add_re, Complex.intCast_re] at hreal
    have hn' : (n : ℝ) < n₀ := by exact_mod_cast hn
    linarith

/-- A lower-bounded spectrum supported in finitely many integer cosets has only
finitely many occupied weights below any real threshold. -/
theorem finite_nonzero_weights_re_lt {F : Finset ℂ}
    (hF : ∀ h, W h ≠ ⊥ → h ∈ integerWeightCosets F)
    {b : ℝ} (hb : ∀ h, W h ≠ ⊥ → b ≤ h.re) (t : ℝ) :
    {h | W h ≠ ⊥ ∧ h.re < t}.Finite := by
  classical
  let G := F.biUnion fun r =>
    (Finset.Icc ⌈b - r.re⌉ ⌊t - r.re⌋).image fun z : ℤ => r + (z : ℂ)
  refine G.finite_toSet.subset ?_
  intro h hh
  obtain ⟨r, hr, z, rfl⟩ := hF h hh.1
  have hlo := hb _ hh.1
  have hhi := hh.2
  simp only [Complex.add_re, Complex.intCast_re] at hlo hhi
  refine Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_image.mpr ⟨z, ?_, rfl⟩⟩
  exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩

/-- If the individual weight spaces are finite dimensional, so is the sum of all
weight spaces below a fixed real threshold. -/
theorem finiteDimensional_weightWindow [∀ h, FiniteDimensional ℂ (W h)]
    {F : Finset ℂ} (hF : ∀ h, W h ≠ ⊥ → h ∈ integerWeightCosets F)
    {b : ℝ} (hb : ∀ h, W h ≠ ⊥ → b ≤ h.re) (t : ℝ) :
    FiniteDimensional ℂ (⨆ h : ℂ, ⨆ _ : h.re < t, W h : Submodule ℂ M) := by
  let s := {h | W h ≠ ⊥ ∧ h.re < t}
  have hs : s.Finite := finite_nonzero_weights_re_lt W hF hb t
  have heq : (⨆ h : ℂ, ⨆ _ : h.re < t, W h) = ⨆ h ∈ s, W h := by
    apply le_antisymm
    · refine iSup₂_le (fun h ht => ?_)
      by_cases hn : W h = ⊥
      · simp [hn]
      · exact le_iSup_of_le h (le_iSup_of_le (show h ∈ s from ⟨hn, ht⟩) le_rfl)
    · exact iSup₂_le (fun h hh => le_iSup_of_le h (le_iSup_of_le hh.2 le_rfl))
  rw [heq, ← hs.coe_toFinset]
  exact Module.Finite.iff_fg.mpr
    (Submodule.fg_biSup hs.toFinset W (fun h _ => Module.Finite.iff_fg.mp inferInstance))

end LowerBounds

section Jordan

private theorem isInternal_maxGenEigenspace
    (hdecomp : ⨆ h : ℂ, (B.L 0).maxGenEigenspace h = ⊤) :
    DirectSum.IsInternal (B.L 0).maxGenEigenspace :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨(B.L 0).independent_maxGenEigenspace, hdecomp⟩

/-- On each actual generalized weight space, subtract its weight from `L(0)`. -/
def weightNilpotentPart (hdecomp : ⨆ h : ℂ, (B.L 0).maxGenEigenspace h = ⊤) :
    End ℂ M := by
  let W := (B.L 0).maxGenEigenspace
  letI := DirectSum.IsInternal.chooseDecomposition W (B.isInternal_maxGenEigenspace hdecomp)
  exact (DirectSum.toModule ℂ ℂ M (fun h => (B.L 0 - h • 1).comp (W h).subtype)).comp
    (DirectSum.decomposeLinearEquiv W).toLinearMap

variable (hdecomp : ⨆ h : ℂ, (B.L 0).maxGenEigenspace h = ⊤)

/-- The nilpotent part is the shifted conformal operator on the indicated weight block. -/
theorem weightNilpotentPart_apply_of_mem {h : ℂ} {x : M}
    (hx : x ∈ (B.L 0).maxGenEigenspace h) :
    B.weightNilpotentPart hdecomp x = (B.L 0 - h • 1) x := by
  let W := (B.L 0).maxGenEigenspace
  let : DirectSum.Decomposition W :=
    DirectSum.IsInternal.chooseDecomposition W (B.isInternal_maxGenEigenspace hdecomp)
  change DirectSum.toModule ℂ ℂ M (fun j => (B.L 0 - j • 1).comp (W j).subtype)
    (DirectSum.decomposeLinearEquiv W ((⟨x, hx⟩ : W h) : M)) = _
  rw [DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.toModule_lof]
  rfl

private theorem shifted_L_zero_mem_maxGenEigenspace {h : ℂ} {x : M}
    (hx : x ∈ (B.L 0).maxGenEigenspace h) :
    (B.L 0 - h • 1) x ∈ (B.L 0).maxGenEigenspace h := by
  obtain ⟨k, hk⟩ := (End.mem_maxGenEigenspace _ _ _).1 hx
  refine (End.mem_maxGenEigenspace _ _ _).2 ⟨k, ?_⟩
  let T : End ℂ M := B.L 0 - h • 1
  change (T ^ k * T) x = 0
  rw [← pow_succ, pow_succ', mul_apply_eq_comp, hk, map_zero]

/-- Powers of the Jordan part agree with powers of the shifted conformal operator on each block. -/
theorem pow_weightNilpotentPart_apply_of_mem {h : ℂ} {x : M}
    (hx : x ∈ (B.L 0).maxGenEigenspace h) (k : ℕ) :
    (B.weightNilpotentPart hdecomp ^ k) x = ((B.L 0 - h • 1) ^ k) x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ, mul_apply_eq_comp, B.weightNilpotentPart_apply_of_mem hdecomp hx]
    exact ih (B.shifted_L_zero_mem_maxGenEigenspace hx)

/-- The nilpotent part commutes with homogeneous modes and hence with every state mode. -/
theorem weightNilpotentPart_commute_ncoeff (a : V) (n : ℤ) :
    Commute (B.weightNilpotentPart hdecomp) ((B.field a)[[n]]) := by
  let W := (B.L 0).maxGenEigenspace
  let : DirectSum.Decomposition W :=
    DirectSum.IsInternal.chooseDecomposition W (B.isInternal_maxGenEigenspace hdecomp)
  change B.weightNilpotentPart hdecomp * (B.field a)[[n]] =
    (B.field a)[[n]] * B.weightNilpotentPart hdecomp
  apply DirectSum.decompose_lhom_ext W
  intro h
  ext x
  change B.weightNilpotentPart hdecomp (((B.field a)[[n]]) (x : M)) =
    ((B.field a)[[n]]) (B.weightNilpotentPart hdecomp (x : M))
  have ha : a ∈ ⨆ d, A.grading d := by
    rw [A.isInternal_grading.submodule_iSup_eq_top]
    trivial
  refine Submodule.iSup_induction A.grading
    (motive := fun a => B.weightNilpotentPart hdecomp (((B.field a)[[n]]) (x : M)) =
      ((B.field a)[[n]]) (B.weightNilpotentPart hdecomp (x : M))) ha ?_ ?_ ?_
  · intro d a ha
    have hm := B.ncoeff_mem_genEigenspace_L_zero ha n x.property
    rw [B.weightNilpotentPart_apply_of_mem hdecomp hm,
      B.weightNilpotentPart_apply_of_mem hdecomp x.property]
    exact LinearMap.congr_fun (B.L_zero_sub_smul_ncoeff ha n h) x
  · simp
  · intro a b ha hb
    simp [map_add, ha, hb]

/-- In a finitely generated generalized module one power of the Jordan part kills the module. -/
theorem isNilpotent_weightNilpotentPart {S : Finset M}
    (hgen : B.stableClosure (Submodule.span ℂ (↑S : Set M)) = ⊤) :
    IsNilpotent (B.weightNilpotentPart hdecomp) := by
  classical
  obtain ⟨G, hw, hG⟩ := B.exists_homogeneous_generators hdecomp hgen
  let N := B.weightNilpotentPart hdecomp
  have hk (p : G) : ∃ k : ℕ, (N ^ k) p.val.1 = 0 := by
    obtain ⟨k, hk⟩ := (End.mem_maxGenEigenspace _ _ _).1 (hw p.val p.property)
    exact ⟨k, (B.pow_weightNilpotentPart_apply_of_mem hdecomp (hw p.val p.property) k).trans hk⟩
  choose depth hdepth using hk
  let k := Finset.univ.sup depth
  have hstable : B.IsStable (LinearMap.ker (N ^ k)) := by
    rw [B.isStable_iff]
    intro a n x hx
    rw [LinearMap.mem_ker] at hx ⊢
    have hcomm := (B.weightNilpotentPart_commute_ncoeff hdecomp a n).pow_left k
    have he : (N ^ k * (B.field a)[[n]]) x = ((B.field a)[[n]] * N ^ k) x :=
      LinearMap.congr_fun hcomm.eq x
    simpa only [mul_apply_eq_comp, hx, map_zero] using he
  have htop : LinearMap.ker (N ^ k) = ⊤ := by
    apply top_unique
    rw [← hG, B.stableClosure_le _ _ hstable, Submodule.span_le]
    intro x hx
    obtain ⟨p, hp, rfl⟩ := hx
    let g : G := ⟨p, hp⟩
    have hle : depth g ≤ k := Finset.le_sup (Finset.mem_univ g)
    apply N.iterateKer.monotone hle
    exact hdepth g
  exact ⟨k, LinearMap.ker_eq_top.mp htop⟩

include hdecomp in
/-- The same exponent bounds the generalized-eigenspace depth at every weight. -/
theorem exists_uniform_generalizedWeightDepth {S : Finset M}
    (hgen : B.stableClosure (Submodule.span ℂ (↑S : Set M)) = ⊤) :
    ∃ k : ℕ, ∀ h, (B.L 0).maxGenEigenspace h = (B.L 0).genEigenspace h k := by
  obtain ⟨k, hk⟩ := B.isNilpotent_weightNilpotentPart hdecomp hgen
  refine ⟨k, fun h => le_antisymm (fun x hx => ?_) ((B.L 0).genEigenspace_le_maximal h k)⟩
  rw [End.mem_genEigenspace_nat, LinearMap.mem_ker,
    ← B.pow_weightNilpotentPart_apply_of_mem hdecomp hx, hk, LinearMap.zero_apply]

end Jordan

end TauCeti.FormalVertexAxioms.WeakModule
