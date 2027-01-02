/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.FiniteEnergyCylinder
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Symplectic.Floer.Curvature.CompactSupport

/-!
# Families of continuation data

Let `ω` be a nondegenerate two-form on a closed manifold `M`, and let `(H₀, J₀)` and `(H₁, J₁)` be
periodic Hamiltonians and almost complex structures. A **family of continuation data** between them
over a set `C` of parameters in a normed space `P` consists of continuation data `(H_p, J_p)`
(`TauCeti.SmoothTwoForm.IsContinuationData`) for `p ∈ C`, smooth jointly in `p`, which are
`(H₀, J₀)` for `s` near `-∞` and `(H₁, J₁)` for `s` near `∞`, uniformly in `p`. The ends do not
depend on `p`. For `P = ℝ` and `C = [0, 1]` this is a homotopy with fixed ends between two choices
of continuation data, as used to compare their continuation maps.

Two choices of Hamiltonians between the same ends, with the same almost complex structures, are
joined by the linear homotopy, which is a family of continuation data
(`TauCeti.SmoothTwoForm.isContinuationDataFamily_lineMap`).

For a family over a compact set the curvature `∂ₛH_p` is bounded, and it vanishes outside a part
`|s| ≤ r` of the cylinder that does not depend on `p`. So its integral along maps to `M` is bounded
by a constant that depends neither on the map nor on `p ∈ C`.

## Main definitions

In the namespace `TauCeti.SmoothTwoForm`:

* `IsContinuationDataFamily hω H₀ H₁ J₀ J₁ C H J`: `H` and `J` are a family of continuation data
  from `(H₀, J₀)` to `(H₁, J₁)` over `C`.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `IsContinuationDataFamily.isContinuationData`: the members of a family are continuation data.
* `IsContinuationData.isContinuationDataFamily`: the constant families.
* `isContinuationDataFamily_lineMap`: the linear homotopy between two Hamiltonians on the cylinder.
* `IsContinuationDataFamily.exists_forall_abs_setIntegral_hamiltonianCurvature_le`: the integrated
  curvature is bounded, uniformly in the parameter and over all continuous maps to `M`.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Section 3.4, on homotopies of continuation data.
* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial volume*,
  Progr. Math. 133 (1995), 483–524, on continuation maps of capped Floer complexes.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer

variable {E G M P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M] [NormedAddCommGroup P] [NormedSpace ℝ P] {ω : SmoothTwoForm I M}

/-- **Families of continuation data** from `(H₀, J₀)` to `(H₁, J₁)` over a set `C` of parameters,
for a nondegenerate two-form `ω`: Hamiltonians `H_p(s, t)` and almost complex structures `J_p(s, t)`
tamed by `ω`, of period one in `t`, which are smooth jointly in `p`, in `(s, t)` and in the point of
`M` at the parameters `p ∈ C`, and which are `H₀(t)` and `J₀(t)` for `s` near `-∞`, and `H₁(t)` and
`J₁(t)` for `s` near `∞`, uniformly in `p ∈ C`. -/
structure IsContinuationDataFamily (hω : ω.IsNondegenerate) (H₀ H₁ : ℝ → M → ℝ)
    (J₀ J₁ : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (C : Set P)
    (H : P → ℝ × ℝ → M → ℝ)
    (J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) : Prop where
  /-- The Hamiltonians are smooth jointly in the parameter. -/
  contMDiffAt : ∀ p ∈ C, ∀ z x,
    ContMDiffAt ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
      (fun q : (P × (ℝ × ℝ)) × M ↦ H q.1.1 q.1.2 q.2) ((p, z), x)
  /-- The Hamiltonians have period one in `t`. -/
  apply_add_one : ∀ p ∈ C, ∀ s t, H p (s, t + 1) = H p (s, t)
  /-- The almost complex structures are smooth in the charts of `M`, jointly in the parameter. -/
  contDiffOn_almostComplex : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α (uncurry J))
    ((C ×ˢ univ) ×ˢ (extChartAt I α).target)
  /-- The almost complex structures have period one in `t`. -/
  almostComplex_add_one : ∀ p ∈ C, ∀ s t, J p (s, t + 1) = J p (s, t)
  /-- The almost complex structures are tamed by `ω`. -/
  tames : ∀ p ∈ C, ∀ z x, (hω.symplecticFormAt x).Tames (J p z x)
  /-- Near `s = -∞` the data are those of the left end. -/
  eventually_atBot : ∀ᶠ s in atBot, ∀ p ∈ C, ∀ t, H p (s, t) = H₀ t ∧ J p (s, t) = J₀ t
  /-- Near `s = ∞` the data are those of the right end. -/
  eventually_atTop : ∀ᶠ s in atTop, ∀ p ∈ C, ∀ t, H p (s, t) = H₁ t ∧ J p (s, t) = J₁ t

variable {hω : ω.IsNondegenerate} {H₀ H₁ : ℝ → M → ℝ}
  {J₀ J₁ : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {C : Set P}

/-- **Constant families.** One choice of continuation data, for all parameters, is a family of
continuation data. -/
theorem IsContinuationData.isContinuationDataFamily {H : ℝ × ℝ → M → ℝ}
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hD : IsContinuationData hω H₀ H₁ J₀ J₁ H J) (C : Set P) :
    IsContinuationDataFamily hω H₀ H₁ J₀ J₁ C (fun _ ↦ H) fun _ ↦ J where
  contMDiffAt _ _ _ _ :=
    (hD.contMDiff.comp (contMDiff_fst.snd.prodMk contMDiff_snd)).contMDiffAt
  apply_add_one _ _ := hD.apply_add_one
  contDiffOn_almostComplex α := contDiffOn_almostComplexInChartAt_uncurry_const
    (hD.contDiffOn_almostComplex α) fun _ hp ↦ ⟨mem_univ _, hp.2⟩
  almostComplex_add_one _ _ := hD.almostComplex_add_one
  tames _ _ := hD.tames
  eventually_atBot := hD.eventually_atBot.mono fun _ h _ _ ↦ h
  eventually_atTop := hD.eventually_atTop.mono fun _ h _ _ ↦ h

/-- **The linear homotopy between two choices of continuation data.** Let `(H, J)` and `(H', J)` be
continuation data between the same ends, with the same almost complex structures. Then
`(1 - p) H + p H'` and `J` are a family of continuation data, over any set of parameters `p ∈ ℝ`. -/
theorem isContinuationDataFamily_lineMap {H H' : ℝ × ℝ → M → ℝ}
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hD : IsContinuationData hω H₀ H₁ J₀ J₁ H J) (hD' : IsContinuationData hω H₀ H₁ J₀ J₁ H' J)
    (C : Set ℝ) :
    IsContinuationDataFamily hω H₀ H₁ J₀ J₁ C (fun p ↦ AffineMap.lineMap H H' p) fun _ ↦ J where
  contMDiffAt p hp z x := by
    have h := (hD.isContinuationDataFamily C).contMDiffAt p hp z x
    have h' := (hD'.isContinuationDataFamily C).contMDiffAt p hp z x
    have hfst : ContMDiffAt ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (fun q : (ℝ × (ℝ × ℝ)) × M ↦ q.1.1) ((p, z), x) := contMDiff_fst.fst.contMDiffAt
    refine ((hfst.mul (h'.sub h)).add h).congr_of_eventuallyEq (.of_forall fun q ↦ ?_)
    simp [AffineMap.lineMap_apply]
  apply_add_one p _ s t := by
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.smul_apply,
      Pi.sub_apply, hD.apply_add_one, hD'.apply_add_one]
  contDiffOn_almostComplex := (hD.isContinuationDataFamily C).contDiffOn_almostComplex
  almostComplex_add_one _ _ := hD.almostComplex_add_one
  tames _ _ := hD.tames
  eventually_atBot := (hD.eventually_atBot.and hD'.eventually_atBot).mono fun s hs p _ t ↦
    ⟨by simp [AffineMap.lineMap_apply, (hs.1 t).1, (hs.2 t).1], (hs.1 t).2⟩
  eventually_atTop := (hD.eventually_atTop.and hD'.eventually_atTop).mono fun s hs p _ t ↦
    ⟨by simp [AffineMap.lineMap_apply, (hs.1 t).1, (hs.2 t).1], (hs.1 t).2⟩

namespace IsContinuationDataFamily

variable {H : P → ℝ × ℝ → M → ℝ}
  {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- The members of a family of continuation data are continuation data. -/
theorem isContinuationData (hD : IsContinuationDataFamily hω H₀ H₁ J₀ J₁ C H J) {p : P}
    (hp : p ∈ C) : IsContinuationData hω H₀ H₁ J₀ J₁ (H p) (J p) where
  contMDiff q := (hD.contMDiffAt p hp q.1 q.2).contMDiffAt_prod_prod_slice_right
  apply_add_one := hD.apply_add_one p hp
  contDiffOn_almostComplex α := contDiffOn_almostComplexInChartAt_of_uncurry
    (hD.contDiffOn_almostComplex α) fun _ hq ↦ ⟨⟨hp, mem_univ _⟩, hq.2⟩
  almostComplex_add_one := hD.almostComplex_add_one p hp
  tames := hD.tames p hp
  eventually_atBot := hD.eventually_atBot.mono fun _ h ↦ h p hp
  eventually_atTop := hD.eventually_atTop.mono fun _ h ↦ h p hp

/-- A family of continuation data restricts to smaller sets of parameters. -/
theorem mono (hD : IsContinuationDataFamily hω H₀ H₁ J₀ J₁ C H J) {C' : Set P} (h : C' ⊆ C) :
    IsContinuationDataFamily hω H₀ H₁ J₀ J₁ C' H J where
  contMDiffAt p hp := hD.contMDiffAt p (h hp)
  apply_add_one p hp := hD.apply_add_one p (h hp)
  contDiffOn_almostComplex α := (hD.contDiffOn_almostComplex α).mono
    (prod_mono_left (prod_mono_left h))
  almostComplex_add_one p hp := hD.almostComplex_add_one p (h hp)
  tames p hp := hD.tames p (h hp)
  eventually_atBot := hD.eventually_atBot.mono fun _ hs p hp ↦ hs p (h hp)
  eventually_atTop := hD.eventually_atTop.mono fun _ hs p hp ↦ hs p (h hp)

/-- The data of a family are those of the ends outside a bounded range `|s| < r`, which does not
depend on the parameter. -/
theorem exists_forall_eq (hD : IsContinuationDataFamily hω H₀ H₁ J₀ J₁ C H J) :
    ∃ r : ℝ, 0 ≤ r ∧
      (∀ p ∈ C, ∀ z : ℝ × ℝ, z.1 ≤ -r → H p z = H₀ z.2 ∧ J p z = J₀ z.2) ∧
        ∀ p ∈ C, ∀ z : ℝ × ℝ, r ≤ z.1 → H p z = H₁ z.2 ∧ J p z = J₁ z.2 := by
  obtain ⟨a, ha⟩ := Filter.eventually_atBot.1 hD.eventually_atBot
  obtain ⟨b, hb⟩ := Filter.eventually_atTop.1 hD.eventually_atTop
  exact ⟨max 0 (max (-a) b), le_max_left _ _,
    fun p hp z hz ↦ ha z.1 (by linarith [le_max_right 0 (max (-a) b), le_max_left (-a) b]) p hp z.2,
    fun p hp z hz ↦ hb z.1 (by linarith [le_max_right 0 (max (-a) b), le_max_right (-a) b]) p hp
      z.2⟩

/-- The Hamiltonian vector fields of a family of continuation data are smooth in the charts of `M`,
jointly in the parameter. -/
theorem contDiffOn_hamiltonianVectorFieldInChartAt
    (hD : IsContinuationDataFamily hω H₀ H₁ J₀ J₁ C H J) (α : M) :
    ContDiffOn ℝ (⊤ : ℕ∞) (ω.hamiltonianVectorFieldInChartAt α (uncurry H))
      ((C ×ˢ univ) ×ˢ (extChartAt I α).target) :=
  hω.contDiffOn_hamiltonianVectorFieldInChartAt (fun q hq x ↦ by
    simpa only [uncurry_def] using contMDiffAt_prod_prod_modelWithCornersSelf_iff.1
      ((hD.contMDiffAt q.1 hq.1 q.2 x).of_le (by simp))) α

/-- **The integrated curvature of a compact family of continuation data is bounded.** Let the
parameters of the family run over a compact set `C`. The integral of the curvature `∂ₛH_p` over the
cylinder, along a continuous map `u` to a closed manifold, is bounded independently of `u` and of
`p ∈ C`. -/
theorem exists_forall_abs_setIntegral_hamiltonianCurvature_le [CompactSpace M]
    [FiniteDimensional ℝ P] (hD : IsContinuationDataFamily hω H₀ H₁ J₀ J₁ C H J)
    (hC : IsCompact C) :
    ∃ B : ℝ, ∀ p ∈ C, ∀ u : ℝ × ℝ → M, Continuous u →
      |∫ z in univ ×ˢ Icc 0 1, ω.hamiltonianCurvature (fun _ _ ↦ 0) (H p) z (u z)| ≤ B := by
  obtain ⟨r, -, hr₀, hr₁⟩ := hD.exists_forall_eq
  have : IsManifold I 1 M := IsManifold.of_le (n := (⊤ : ℕ∞)) (by simp)
  -- The family is `C¹` over an open set `W` of pairs `(p, z)`, so the curvature is continuous.
  let f : (P × (ℝ × ℝ)) × M → ℝ := fun q ↦ H q.1.1 q.1.2 q.2
  let W : Set (P × (ℝ × ℝ)) :=
    {q | ∀ x ∈ univ, ContMDiffAt ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1 f (q, x)}
  have hW : IsOpen W := isOpen_iff_eventually.2 fun q hq ↦
    isCompact_univ.eventually_forall_of_forall_eventually fun x hx ↦
      (isOpen_setOfPred_contMDiffAt (by simp)).mem_nhds (hq x hx)
  have hsub : C ×ˢ (Icc (-r) r ×ˢ Icc (0 : ℝ) 1) ⊆ W :=
    fun q hq x _ ↦ (hD.contMDiffAt q.1 hq.1 q.2 x).of_le (by simp)
  obtain ⟨B, hB⟩ := ((hC.prod (isCompact_Icc.prod isCompact_Icc)).prod
    isCompact_univ).exists_bound_of_continuousOn
      ((hω.continuousOn_hamiltonianCurvature_family hW (Ks := fun _ _ _ ↦ 0)
        (fun _ _ _ ↦ contMDiffAt_const) fun q hq x ↦ hq x (mem_univ x)).mono (prod_mono_left hsub))
  exact ⟨_, fun p hp u hu ↦
    (ω.integrableOn_and_abs_setIntegral_hamiltonianCurvature_le_of_forall_abs_le
      ((hD.isContinuationData hp).contMDiff.of_le (by simp)) (fun z hz ↦ (hr₀ p hp z hz).1)
      (fun z hz ↦ (hr₁ p hp z hz).1) (fun z hz x ↦ hB ((p, z), x) ⟨⟨hp, hz⟩, mem_univ _⟩) hu).2⟩

end IsContinuationDataFamily

end TauCeti.SmoothTwoForm
