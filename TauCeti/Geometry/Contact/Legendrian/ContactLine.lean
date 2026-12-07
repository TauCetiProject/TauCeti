/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Legendrian.FirstJet
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.FirstJet.Cartan.Map
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic

/-!
# Legendrian first-jet neighbourhoods inducing a given identification of contact lines

Let `D` be a contact structure on a manifold `M` of dimension `2 n + 1`, given by its hyperplanes
alone, let `ι : Λ → M` be a Legendrian embedding, and let `V` be a smooth real line bundle over
`Λ` identified with the contact line `TM ⧸ D` along `ι` by linear maps
`λ q : T_(ι q) M → V q` with kernel `D (ι q)`. The Legendrian neighbourhood theorem modelled on
first jets (`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_map_mfderiv_cartanDistribution_eq`)
gives a partial diffeomorphism `φ` from the total space of the first-jet bundle `J¹V` to `M`,
defined near the zero section, with `φ (0_q) = ι q` and carrying the Cartan contact structure onto
`D`. Its differential at the zero jet `0_q` identifies the contact line of `J¹V` there, which the
`V q`-valued Cartan form `θ` identifies with `V q`, with `TM ⧸ D` at `ι q`; but this identification
need not be `λ q`.

This file proves that when `λ` is smooth, `φ` can be chosen to induce exactly `λ`: at every zero
jet,

`λ q (dφ_(0_q) w) = θ_(0_q) w`

(`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_apply_mfderiv_eq_cartanForm`).
So the canonical line-valued forms correspond along `Λ`: the Cartan form of `J¹V` is the pullback
of the quotient map `TM → TM ⧸ D ≅ V` read through `λ`.

The correction is a change of trivialization of the model. Since `dφ_(0_q)` carries the Cartan
hyperplane, the kernel of `θ_(0_q)`, onto `D (ι q)`, the kernel of `λ q`, and both maps take values
in the line `V q`, there is a unique `g q ≠ 0` with `λ q ∘ dφ_(0_q) = g q • θ_(0_q)`. Read in a
first-jet chart, `g q` is the value of the smooth family `λ ∘ dφ` on the vertical vector
`(0, 1, 0)`, on which the Cartan form takes the value `1`, so `g` is smooth. Multiplication by
`(g q)⁻¹` is then a smooth automorphism `Φ` of `V`, and its first-jet prolongation `J¹Φ` is a
diffeomorphism of `J¹V` fixing the zero section, preserving the Cartan structure and satisfying
`θ (dJ¹Φ w) = Φ (θ w)`
(`TauCeti.FirstJetBundle.cartanForm_mfderiv_totalSpaceMap`). The composite `φ ∘ J¹Φ` has all the
properties of `φ` and induces `λ`.

As for the uncorrected theorem, neither compactness of `Λ` nor closedness of `ι(Λ)` is assumed,
and `V`, hence the contact line along `ι`, may be nontrivial.

## Main results

* `TauCeti.SmoothEmbedding.exists_partialDiffeomorph_apply_mfderiv_eq_cartanForm`:
  the Legendrian neighbourhood theorem modelled on first jets of a line bundle, by a
  contactomorphism inducing a given smooth identification of that line bundle with the contact
  line.

## References

* S. Courte and S. Guillermou, *Introduction to symplectic and contact geometry*, course notes,
  Université Grenoble Alpes (2018), Theorem 3.13 (the Legendrian neighbourhood theorem).
* H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics 109
  (2008), Section 2.5 (neighbourhood theorems for Legendrian submanifolds).
-/

public section

noncomputable section

open Bundle Set Function
open scoped Manifold ContDiff Topology

namespace TauCeti.SmoothEmbedding

open FirstJetBundle

variable {F G M : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace M] [ChartedSpace G M] [IsManifold J ∞ M]
  {D : Π x : M, Submodule ℝ (TangentSpace J x)}
  {E H Λ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace Λ] [ChartedSpace H Λ] [IsManifold I ∞ Λ]
  {V : Λ → Type*} [TopologicalSpace (TotalSpace ℝ V)] [∀ q, AddCommGroup (V q)]
  [∀ q, Module ℝ (V q)] [∀ q, TopologicalSpace (V q)] [∀ q, IsTopologicalAddGroup (V q)]
  [∀ q, ContinuousSMul ℝ (V q)] [FiberBundle ℝ V] [VectorBundle ℝ ℝ V]
  [ContMDiffVectorBundle ∞ ℝ V I]

/-! ### The ratio of the two identifications of the contact line -/

omit [FiniteDimensional ℝ F] [IsManifold J ∞ M] [FiniteDimensional ℝ E]
  [∀ q, IsTopologicalAddGroup (V q)] [∀ q, ContinuousSMul ℝ (V q)] in
/-- At a first jet `j` in its source, a partial diffeomorphism `φ` from `J¹V` to `M` carrying the
Cartan distribution onto `D` carries the Cartan form at `j` to a nonzero multiple of every linear
map `l : T_(φ j) M → V_(π j)` with kernel `D (φ j)`. -/
private theorem exists_ne_zero_smul_cartanForm
    (φ : PartialDiffeomorph (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) J
      (TotalSpace (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V)) M ∞)
    (hφC : ∀ x ∈ φ.source, (cartanDistribution I ℝ V x).map
      (mfderiv (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) J φ x).toLinearMap = D (φ x))
    {j : TotalSpace (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V)} (hj : j ∈ φ.source)
    (l : TangentSpace J (φ j) →L[ℝ] V j.proj) (hl : LinearMap.ker l.toLinearMap = D (φ j)) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ w,
      l (mfderiv (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) J φ j w) = c • cartanForm I ℝ V j w := by
  set A := mfderiv (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) J φ j
  set ℓ := (trivializationAt ℝ V j.proj).continuousLinearMapAt ℝ j.proj
  have hinj : Injective A := (φ.isInvertible_mfderiv (by simp) hj).injective
  -- `l ∘ A` and the Cartan form have the same kernel, the Cartan hyperplane.
  have hker (w) : l (A w) = 0 ↔ cartanForm I ℝ V j w = 0 := by
    have h : l (A w) = 0 ↔ A w ∈ LinearMap.ker l.toLinearMap := LinearMap.mem_ker.symm
    rw [h, hl, ← mem_cartanDistribution_iff_cartanForm_eq_zero, ← hφC j hj, Submodule.mem_map]
    exact ⟨fun ⟨u, hu, huw⟩ ↦ hinj huw ▸ hu, fun hw ↦ ⟨w, hw, rfl⟩⟩
  -- The trivialization of `V` at `π j` is injective on the fibre over `π j`.
  have hℓ (v : V j.proj) (hv : ℓ v = 0) : v = 0 := by
    rw [← (trivializationAt ℝ V j.proj).symmL_continuousLinearMapAt (R := ℝ)
      (mem_baseSet_trivializationAt ℝ V j.proj) v, hv, map_zero]
  obtain ⟨w₀, hw₀⟩ := cartanForm_surjective (I := I) (V := V) j
    ((trivializationAt ℝ V j.proj).symmL ℝ j.proj 1)
  have hw₀' : ℓ (cartanForm I ℝ V j w₀) = 1 := by
    rw [hw₀, (trivializationAt ℝ V j.proj).continuousLinearMapAt_symmL (R := ℝ)
      (mem_baseSet_trivializationAt ℝ V j.proj)]
  refine ⟨ℓ (l (A w₀)), fun h ↦ ?_, fun w ↦ ?_⟩
  · -- If the multiple vanished, `w₀` would lie in the Cartan hyperplane.
    rw [(hker w₀).1 (hℓ _ h), map_zero] at hw₀'
    exact zero_ne_one hw₀'
  · set t := ℓ (cartanForm I ℝ V j w)
    -- `w - t • w₀` lies in the common kernel.
    have hk : cartanForm I ℝ V j (w - t • w₀) = 0 :=
      hℓ _ (by rw [map_sub, map_smul, map_sub, map_smul, hw₀', smul_eq_mul, mul_one, sub_self])
    have hk' := (hker _).2 hk
    rw [map_sub, map_smul, map_sub, map_smul, sub_eq_zero] at hk'
    refine sub_eq_zero.1 (hℓ _ ?_)
    rw [map_sub, hk', map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]

omit [FiniteDimensional ℝ F] [IsManifold J ∞ M] [FiniteDimensional ℝ E]
  [∀ q, IsTopologicalAddGroup (V q)] [∀ q, ContinuousSMul ℝ (V q)] in
/-- The tangent vector at a first jet `j` with coordinates `(0, 1, 0)` in the chart at a first jet
`j₀`, a vertical vector, has Cartan form `1` in the trivialization of `V` at `π j₀`. -/
private theorem continuousLinearMapAt_cartanForm_symmL
    {j₀ j : TotalSpace (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V)}
    (hj : j.proj ∈ baseSet (H := H) ℝ V j₀.proj) :
    (trivializationAt ℝ V j₀.proj).continuousLinearMapAt ℝ j.proj
      (cartanForm I ℝ V j
        ((trivializationAt (E × (ℝ × (E →L[ℝ] ℝ))) (TangentSpace (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))))
          j₀).symmL ℝ j (0, 1, 0))) = 1 := by
  have hs : j ∈ (chartAt (ModelProd H (ℝ × (E →L[ℝ] ℝ))) j₀).source := by
    rw [FiberBundle.chartedSpace_chartAt]
    simp only [mfld_simps]
    refine ⟨?_, ((mem_baseSet_iff ℝ V).1 hj).2⟩
    rw [Trivialization.mem_source, baseSet_trivializationAt]
    exact hj
  have hκ := mdifferentiableAt_extChartAt (I := I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) hs
  rw [← coordCartanForm_mvfderiv_extChartAt hj hκ, mvfderiv_apply_eq_mfderiv_apply,
    ← TangentBundle.continuousLinearMapAt_trivializationAt hs]
  -- `erw`: the derivative of the chart lands in the tangent space of the model space, which is the
  -- model space itself only through the `TangentSpace` synonym.
  erw [Trivialization.continuousLinearMapAt_symmL _
    (by rwa [TangentBundle.trivializationAt_baseSet])]
  rw [coordCartanForm_apply]
  simp

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] [∀ q, IsTopologicalAddGroup (V q)]
  [∀ q, ContinuousSMul ℝ (V q)] in
/-- **The ratio is smooth.** Let `A q` be linear maps from the tangent spaces of `J¹V` along the
zero section to those of `M` along `ι`, smooth in tangent coordinates at `q₀`, and let `λ` be
smooth at `q₀` in the trivialization of `V` at `q₀`. If `λ q ∘ A q = c q • θ_(0_q)` for every `q`,
then `c` is smooth at `q₀`. -/
private theorem contMDiffAt_of_lam_comp_eq_smul_cartanForm {ι : Λ → M} (hι : Continuous ι)
    {lam : Π q, TangentSpace J (ι q) →L[ℝ] V q} {q₀ : Λ}
    (hlam : ContMDiffAt I (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞ (fun q ↦ TotalSpace.mk' (F →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace J x →L[ℝ] ℝ) (ι q)
      ((trivializationAt ℝ V q₀).continuousLinearMapAt ℝ q ∘L lam q)) q₀)
    {A : Π q, TangentSpace (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ)))
      (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q) →L[ℝ] TangentSpace J (ι q)}
    (hA : ContMDiffAt I 𝓘(ℝ, E × (ℝ × (E →L[ℝ] ℝ)) →L[ℝ] F) ∞
      (inTangentCoordinates (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) J
        (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V)) ι A q₀) q₀)
    {c : Λ → ℝ} (hc : ∀ q w, lam q (A q w) =
      c q • cartanForm I ℝ V (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q) w) :
    ContMDiffAt I 𝓘(ℝ) ∞ c q₀ := by
  rw [contMDiffAt_hom_bundle] at hlam
  obtain ⟨-, hP⟩ := hlam
  simp only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
    Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp] at hP
  have hG := (hP.clm_comp hA).clm_apply
    (contMDiffAt_const (c := ((0, 1, 0) : E × (ℝ × (E →L[ℝ] ℝ)))))
  refine hG.congr_of_eventuallyEq ?_
  filter_upwards [hι.continuousAt.preimage_mem_nhds
      ((chartAt G (ι q₀)).open_source.mem_nhds (mem_chart_source G (ι q₀))),
    (isOpen_baseSet (H := H) ℝ V q₀).mem_nhds (mem_baseSet_self ℝ V q₀)] with q hqι hq
  simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_apply]
  have h1 := continuousLinearMapAt_cartanForm_symmL (I := I) (V := V)
    (j₀ := zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q₀)
    (j := zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q) hq
  rw [Trivialization.symmL_continuousLinearMapAt _
      (by rwa [TangentBundle.trivializationAt_baseSet]), hc]
  -- `erw`: the Cartan form at `0_q` takes values in the fibre over `(0_q).proj`, which is `V q`
  -- only up to unfolding the zero section.
  erw [map_smul, h1, smul_eq_mul, mul_one]

/-! ### Rescaling the fibres of the line bundle -/

/-- Multiplication by a nonzero scalar `c q` on the fibre of `V` over `q`. -/
private def smulEquiv (c : Λ → ℝ) (hc : ∀ q, c q ≠ 0) (q : Λ) : V q ≃L[ℝ] V q :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 (c q) (hc q))

omit [TopologicalSpace Λ] [IsManifold I ∞ Λ] [TopologicalSpace (TotalSpace ℝ V)]
  [∀ q, IsTopologicalAddGroup (V q)] [FiberBundle ℝ V] [VectorBundle ℝ ℝ V]
  [ContMDiffVectorBundle ∞ ℝ V I] in
/-- `smulEquiv c hc q` multiplies by `c q`. -/
private theorem smulEquiv_apply (c : Λ → ℝ) (hc : ∀ q, c q ≠ 0) (q : Λ) (v : V q) :
    smulEquiv c hc q v = c q • v :=
  (ContinuousLinearEquiv.smulLeft_apply_apply _ _).trans (Units.smul_mk0 _ _)

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] in
/-- The prolongation of multiplication by `(g q)⁻¹` fixes the zero jet over `q`, and its
differential there multiplies the Cartan form by `(g q)⁻¹`. -/
private theorem cartanForm_mfderiv_totalSpaceMap_smulEquiv {g : Λ → ℝ} (hg0 : ∀ q, (g q)⁻¹ ≠ 0)
    (hΦ : ContMDiff I (I.prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) ∞ (fun q ↦ TotalSpace.mk' (ℝ →L[ℝ] ℝ)
      (E := fun q ↦ V q →L[ℝ] V q) q (smulEquiv (V := V) (fun q ↦ (g q)⁻¹) hg0 q : V q →L[ℝ] V q)))
    (q : Λ) :
    totalSpaceMap I ℝ ℝ (fun y ↦ (smulEquiv (V := V) (fun q ↦ (g q)⁻¹) hg0 y : V y →L[ℝ] V y))
        (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q) =
      zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q ∧
    ∀ w, cartanForm I ℝ V (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q)
        (mfderiv (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ)))
          (totalSpaceMap I ℝ ℝ fun y ↦
            (smulEquiv (V := V) (fun q ↦ (g q)⁻¹) hg0 y : V y →L[ℝ] V y))
          (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q) w) =
        (g q)⁻¹ • cartanForm I ℝ V (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q) w := by
  have hT : totalSpaceMap I ℝ ℝ
      (fun y ↦ (smulEquiv (V := V) (fun q ↦ (g q)⁻¹) hg0 y : V y →L[ℝ] V y))
        (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q) =
      zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q := by
    rw [zeroSection, totalSpaceMap_mk, map_zero]
  set T := totalSpaceMap I ℝ ℝ fun y ↦
    (smulEquiv (V := V) (fun q ↦ (g q)⁻¹) hg0 y : V y →L[ℝ] V y)
  refine ⟨hT, fun w ↦ ?_⟩
  -- The Cartan forms at `T (0_q)` and at `0_q` agree, as these jets have the same coordinates.
  have hsnd : (T (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q)).snd.2 =
      (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q).snd.2 := by
    rw [hT]
  have hθ' (v) : cartanForm I ℝ V (T (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q)) v =
      cartanForm I ℝ V (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q) v := by
    rw [cartanForm_apply, hsnd]
    exact (cartanForm_apply (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q) v).symm
  have hTd : MDifferentiableAt (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) T
      (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q) :=
    (contMDiff_totalSpaceMap (n := 1) (fun y ↦ (hΦ y).of_le (by simp)) _).mdifferentiableAt
      one_ne_zero
  exact (hθ' _).symm.trans ((cartanForm_mfderiv_totalSpaceMap
    (Filter.Eventually.of_forall fun y ↦ (hΦ y).mdifferentiableAt (by simp)) hTd w).trans
      (smulEquiv_apply (fun q ↦ (g q)⁻¹) hg0 q _))

variable [I.Boundaryless] [J.Boundaryless]

omit [FiniteDimensional ℝ F] [IsManifold J ∞ M] [FiniteDimensional ℝ E] [I.Boundaryless]
  [J.Boundaryless] in
/-- **Rescaling the model.** Let `φ` be a partial diffeomorphism from `J¹V` to `M` with the
properties of the Legendrian neighbourhood theorem, with `λ q ∘ dφ_(0_q) = g q • θ_(0_q)` along
the zero section for a smooth nowhere vanishing function `g`. Precomposing `φ` with the
prolongation of multiplication by `g⁻¹` gives a partial diffeomorphism with the same properties
which induces `λ` itself. -/
private theorem exists_partialDiffeomorph_of_apply_mfderiv_eq_smul {ι : Λ → M}
    {lam : Π q, TangentSpace J (ι q) →L[ℝ] V q}
    (φ : PartialDiffeomorph (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) J
      (TotalSpace (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V)) M ∞)
    (hs : range (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V)) ⊆ φ.source)
    (hv : ⇑φ ∘ zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) = ι)
    (hC : ∀ x ∈ φ.source, (cartanDistribution I ℝ V x).map
      (mfderiv (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) J φ x).toLinearMap = D (φ x))
    {g : Λ → ℝ} (hgs : ContMDiff I 𝓘(ℝ) ∞ g) (hg0 : ∀ q, g q ≠ 0)
    (hg : ∀ q w, lam q (mfderiv (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) J φ
      (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q) w) =
        g q • cartanForm I ℝ V (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q) w) :
    ∃ φ : PartialDiffeomorph (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) J
        (TotalSpace (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V)) M ∞,
      range (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V)) ⊆ φ.source ∧
        ⇑φ ∘ zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) = ι ∧
        (∀ x ∈ φ.source, (cartanDistribution I ℝ V x).map
          (mfderiv (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) J φ x).toLinearMap = D (φ x)) ∧
        ∀ q w, lam q (mfderiv (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) J φ
          (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q) w) =
            cartanForm I ℝ V (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q) w := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hg0' (q : Λ) : (g q)⁻¹ ≠ 0 := inv_ne_zero (hg0 q)
  have hΦ : ContMDiff I (I.prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) ∞ (fun q ↦ TotalSpace.mk' (ℝ →L[ℝ] ℝ)
      (E := fun q ↦ V q →L[ℝ] V q) q
        (smulEquiv (V := V) (fun q ↦ (g q)⁻¹) hg0' q : V q →L[ℝ] V q)) :=
    (hgs.inv₀ hg0).smul_section contMDiff_id_endomorphism
  set ψ := totalSpaceDiffeomorph I ℝ ℝ (smulEquiv (fun q ↦ (g q)⁻¹) hg0') hΦ
    (((hgs.inv₀ hg0).inv₀ hg0').smul_section contMDiff_id_endomorphism)
  have hψT : ⇑ψ = totalSpaceMap I ℝ ℝ fun y ↦
      (smulEquiv (V := V) (fun q ↦ (g q)⁻¹) hg0' y : V y →L[ℝ] V y) :=
    coe_totalSpaceDiffeomorph _ _ _
  have hψc : ⇑ψ.toPartialDiffeomorph = ⇑ψ := Diffeomorph.coe_toPartialDiffeomorph ψ
  have hζ (q : Λ) := cartanForm_mfderiv_totalSpaceMap_smulEquiv hg0' hΦ q
  have hsq (q : Λ) : zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q ∈ φ.source :=
    hs (mem_range_self q)
  have hsrc (q : Λ) : zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q ∈
      (ψ.toPartialDiffeomorph.trans φ).source := by
    rw [PartialDiffeomorph.trans_source]
    exact ⟨by simp, by rw [mem_preimage, hψc, hψT, (hζ q).1]; exact hsq q⟩
  refine ⟨ψ.toPartialDiffeomorph.trans φ, fun _ ⟨q, hq⟩ ↦ hq ▸ hsrc q, ?_, fun x hx ↦ ?_,
    fun q w ↦ ?_⟩
  · funext q
    rw [PartialDiffeomorph.coe_trans, hψc, hψT, comp_apply, comp_apply, (hζ q).1]
    exact congrFun hv q
  · have hx' : ψ x ∈ φ.source := by
      rw [PartialDiffeomorph.trans_source, mem_inter_iff, mem_preimage, hψc] at hx
      exact hx.2
    rw [PartialDiffeomorph.mfderiv_trans _ _ hn hx, PartialDiffeomorph.coe_trans, hψc]
    -- The linear map of the composite differential is the composite of the linear maps;
    -- `ContinuousLinearMap.coe_comp` does not rewrite here, as the two differentials are typed
    -- with tangent spaces at the different points `ψ x` and `φ (ψ x)`.
    change (cartanDistribution I ℝ V x).map
      ((mfderiv (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) J φ (ψ x)).toLinearMap ∘ₗ
        (mfderiv (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) ψ
          x).toLinearMap) = D (φ (ψ x))
    have hψC : (cartanDistribution I ℝ V x).map (mfderiv (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ)))
        (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) ψ x).toLinearMap = cartanDistribution I ℝ V (ψ x) :=
      map_mfderiv_cartanDistribution_totalSpaceDiffeomorph _ _ _ x
    rw [Submodule.map_comp, hψC]
    exact hC _ hx'
  · have hTd := hψT ▸ (ψ.contMDiff (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q)
      ).mdifferentiableAt (by simp)
    rw [PartialDiffeomorph.coe_trans, hψc, hψT,
      mfderiv_comp_apply_of_eq (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q)
        (φ.mdifferentiableAt hn (hsq q)) hTd (hζ q).1]
    exact (hg q _).trans ((congrArg (g q • ·) ((hζ q).2 w)).trans
      -- `erw`: as above, the Cartan form at `0_q` takes values in `V (0_q).proj`.
      (by erw [smul_smul, mul_inv_cancel₀ (hg0 q), one_smul]))

/-! ### The neighbourhood theorem -/

/-- **The Legendrian neighbourhood theorem for contact structures, inducing a given identification
of contact lines.** Let `D` be a contact structure on a Hausdorff second-countable manifold `M` of
dimension `2 n + 1`, given by its hyperplanes alone, and let `ι : Λ → M` be a smooth embedding of a
nonempty `n`-manifold which is Legendrian for `D`. Let `V` be a smooth real line bundle over `Λ`
identified with the contact line `TM ⧸ D` along `ι`: `λ q : T_(ι q) M →L V q` is a linear map with
kernel `D (ι q)`, depending smoothly on `q` in the preferred local frames of `V`. Then there is a
partial diffeomorphism `φ` from the total space of the first-jet bundle `J¹V` to `M`, whose source
contains the zero section, with `φ (0_q) = ι q` for every `q`, whose differential carries the
Cartan contact structure of `J¹V` onto `D` at every point of its source, and which induces `λ` on
contact lines along the zero section: `λ q (dφ_(0_q) w)` is the Cartan form of `w`. The contact
line `V` may be a nontrivial line bundle. Neither compactness of `Λ` nor closedness of `ι(Λ)` is
needed. -/
theorem exists_partialDiffeomorph_apply_mfderiv_eq_cartanForm [T2Space M]
    [SecondCountableTopology M] [Nonempty Λ] (hD : IsContactDistribution J ∞ D)
    (ι : SmoothEmbedding I J ∞ Λ M) (hι : IsLegendrianImmersion I D ι)
    (lam : Π q, TangentSpace J (ι q) →L[ℝ] V q)
    (hlam : ∀ q, LinearMap.ker (lam q).toLinearMap = D (ι q))
    (hlams : ∀ q₀, ContMDiffOn I (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞ (fun q ↦ TotalSpace.mk' (F →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace J x →L[ℝ] ℝ) (ι q)
      ((trivializationAt ℝ V q₀).continuousLinearMapAt ℝ q ∘L lam q))
      (trivializationAt ℝ V q₀).baseSet) :
    ∃ φ : PartialDiffeomorph (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) J
        (TotalSpace (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V)) M ∞,
      range (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V)) ⊆ φ.source ∧
        ⇑φ ∘ zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) = ι ∧
        (∀ x ∈ φ.source, (cartanDistribution I ℝ V x).map
          (mfderiv (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) J φ x).toLinearMap = D (φ x)) ∧
        ∀ q w, lam q (mfderiv (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) J φ
          (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q) w) =
            cartanForm I ℝ V (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q) w := by
  obtain ⟨φ, hs, hv, hC⟩ := ι.exists_partialDiffeomorph_map_mfderiv_cartanDistribution_eq hD hι
    lam hlam fun q₀ ↦ (hlams q₀).continuousOn
  have hsq (q : Λ) : zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q ∈ φ.source :=
    hs (mem_range_self q)
  have hφq (q : Λ) : φ (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q) = ι q :=
    congrFun hv q
  have hker (q : Λ) : LinearMap.ker (lam q).toLinearMap =
      D (φ (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q)) :=
    (hlam q).trans (by rw [hφq q])
  -- `λ ∘ dφ = g • θ` along the zero section for a nowhere vanishing function `g`.
  choose g hg0 hg using fun q ↦ exists_ne_zero_smul_cartanForm φ hC (hsq q) (lam q) (hker q)
  -- The ratio `g` is smooth, since `dφ` is smooth in tangent coordinates along the zero section.
  refine exists_partialDiffeomorph_of_apply_mfderiv_eq_smul φ hs hv hC (fun q₀ ↦ ?_) hg0 hg
  have hφs : ContMDiffAt (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) J ∞ φ
      (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q₀) :=
    φ.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds (hsq q₀))
  have hA := ContMDiffAt.mfderiv (fun _ ↦ φ)
    (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V))
    (hφs.comp (q₀, _) contMDiffAt_snd) ((contMDiff_zeroSection ℝ (FirstJetBundle I ℝ V)) q₀)
    (m := ∞) (by simp)
  rw [show (fun q ↦ φ (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q)) = ι from hv]
    at hA
  exact contMDiffAt_of_lam_comp_eq_smul_cartanForm ι.contMDiff.continuous
    ((hlams q₀).contMDiffAt ((trivializationAt ℝ V q₀).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt ℝ V q₀))) hA hg

end TauCeti.SmoothEmbedding
