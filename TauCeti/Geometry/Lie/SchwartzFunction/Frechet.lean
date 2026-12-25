/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.SchwartzFunction.Operations
import TauCeti.Analysis.LocallyConvex.WithSeminorms
import TauCeti.Geometry.Lie.InvariantVectorField.Frame
import TauCeti.Geometry.Manifold.VectorField.Frame.Complete
import TauCeti.Topology.Algebra.Group.Metrizable

/-!
# The space of Schwartz functions on a Lie group is a Fréchet space

Let `G` be a finite-dimensional real Lie group with a height `H`. This file proves that the space
of Schwartz functions relative to `H` is metrizable and complete. It is locally convex
(`TauCeti.LieSchwartzFunction.instLocallyConvexSpace`), so it is a Fréchet space.

Left and right differentiation are linear in the Lie algebra element, so the countably many
seminorms along pairs of words in a basis of the Lie algebra define the topology
(`TauCeti.LieSchwartzFunction.withSeminorms_basis`), which is therefore metrizable.

For completeness, let `u` be a Cauchy sequence. Its derivatives along words in the right-invariant
frame of a basis are uniformly Cauchy, so `u` converges to a smooth function `h` together with its
first left derivatives (`IsLocalFrameOn.exists_contMDiff_tendstoUniformlyOn_frameDerivWord`). The
right derivatives also converge, since `R_Y f (g) = L_{Ad(g) Y} f (g)`. As `L_X u` and `R_X u` are
again Cauchy sequences, this passes to all iterated derivatives `L_w R_v`, and the Schwartz
estimates pass to the pointwise limits.

## Main results

* `TauCeti.LieSchwartzFunction.withSeminorms_basis`: words in a basis define the topology.
* `TauCeti.LieSchwartzFunction.instMetrizableSpace`: the space is metrizable.
* `TauCeti.LieSchwartzFunction.instCompleteSpace`: the space is complete.

## References

* J. Bernstein, B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, §2.5,
  pp. 11–12.
-/

public section

open Filter Function Set Topology TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

open Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {H : GroupHeight G}

namespace LieSchwartzFunction

/-! ### Words in a basis -/

section Basis

variable {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ (GroupLieAlgebra I G))

omit [LieGroup I ∞ G] in
/-- The derivative along a right-invariant field expands in a basis of the Lie algebra. -/
private theorem frameDeriv_mulRightInvariantVectorField_eq_sum (X : GroupLieAlgebra I G)
    (f : G → ℂ) (g : G) :
    frameDeriv I mulRightInvariantVectorField X f g =
      ∑ i, b.repr X i • frameDeriv I mulRightInvariantVectorField (b i) f g := by
  have h := map_sum (AddMonoidHom.mk' (fun X : GroupLieAlgebra I G ↦
    frameDeriv I mulRightInvariantVectorField X f g) fun X Y ↦ by
      simp only [frameDeriv_apply, mulRightInvariantVectorField_add, Pi.add_apply, map_add])
    (fun i ↦ b.repr X i • b i) Finset.univ
  simp only [AddMonoidHom.mk'_apply, b.sum_repr] at h
  rw [h]
  simp only [frameDeriv_apply, mulRightInvariantVectorField_smul, Pi.smul_apply, map_smul]

omit [LieGroup I ∞ G] in
/-- The derivative along a left-invariant field expands in a basis of the Lie algebra. -/
private theorem frameDeriv_mulInvariantVectorField_eq_sum (X : GroupLieAlgebra I G)
    (f : G → ℂ) (g : G) :
    frameDeriv I mulInvariantVectorField X f g =
      ∑ i, b.repr X i • frameDeriv I mulInvariantVectorField (b i) f g := by
  have h := map_sum (AddMonoidHom.mk' (fun X : GroupLieAlgebra I G ↦
    frameDeriv I mulInvariantVectorField X f g) fun X Y ↦ by
      simp only [frameDeriv_apply, mulInvariantVectorField_add, Pi.add_apply, map_add])
    (fun i ↦ b.repr X i • b i) Finset.univ
  simp only [AddMonoidHom.mk'_apply, b.sum_repr] at h
  rw [h]
  simp only [frameDeriv_apply, mulInvariantVectorField_smul, Pi.smul_apply, map_smul]

/-- Left differentiation of Schwartz functions expands in a basis of the Lie algebra. -/
theorem leftDeriv_eq_sum_basis [CompleteSpace E] (X : GroupLieAlgebra I G)
    (f : LieSchwartzFunction I H) : leftDeriv X f = ∑ i, b.repr X i • leftDeriv (b i) f := by
  refine toContMDiffMap_injective (ContMDiffMap.ext fun g ↦ ?_)
  have h := frameDeriv_mulRightInvariantVectorField_eq_sum b X f g
  rw [← coe_leftDeriv] at h
  simp only [← coe_leftDeriv] at h
  simpa using h

/-- Right differentiation of Schwartz functions expands in a basis of the Lie algebra. -/
theorem rightDeriv_eq_sum_basis (X : GroupLieAlgebra I G) (f : LieSchwartzFunction I H) :
    rightDeriv X f = ∑ i, b.repr X i • rightDeriv (b i) f := by
  refine toContMDiffMap_injective (ContMDiffMap.ext fun g ↦ ?_)
  have h := frameDeriv_mulInvariantVectorField_eq_sum b X f g
  rw [← coe_rightDeriv] at h
  simp only [← coe_rightDeriv] at h
  simpa using h

variable [CompleteSpace E]

omit [Fintype ι] in
/-- A Schwartz seminorm is bounded by finitely many Schwartz seminorms along words in a basis, with
the same exponent. -/
private theorem exists_seminorm_le_basis [Finite ι] (w v : List (GroupLieAlgebra I G)) :
    ∃ (s : Finset (List ι × List ι)) (C : ℝ), 0 ≤ C ∧
      ∀ (r : ℕ) (f : LieSchwartzFunction I H),
        seminorm r w v f ≤ C * ∑ p ∈ s, seminorm r (p.1.map b) (p.2.map b) f := by
  classical
  have := Fintype.ofFinite ι
  -- If a derivative `T` expands into the `T i`, a bound of a seminorm `p` gives one of `p ∘ T`.
  have step {w v w' v' : List (GroupLieAlgebra I G)} {x : ι → ℝ} {σ : ι → List ι × List ι →
      List ι × List ι} {T : LieSchwartzFunction I H → LieSchwartzFunction I H}
      {T' : ι → LieSchwartzFunction I H → LieSchwartzFunction I H}
      (hT : ∀ f, T f = ∑ i, x i • T' i f)
      (hp : ∀ r f, seminorm r w' v' f = seminorm r w v (T f))
      (hσ : ∀ r i (p : List ι × List ι) f, seminorm r (p.1.map b) (p.2.map b) (T' i f) =
        seminorm r ((σ i p).1.map b) ((σ i p).2.map b) f)
      (h : ∃ (s : Finset (List ι × List ι)) (C : ℝ), 0 ≤ C ∧
        ∀ (r : ℕ) (f : LieSchwartzFunction I H),
          seminorm r w v f ≤ C * ∑ p ∈ s, seminorm r (p.1.map b) (p.2.map b) f) :
      ∃ (s : Finset (List ι × List ι)) (C : ℝ), 0 ≤ C ∧
        ∀ (r : ℕ) (f : LieSchwartzFunction I H),
          seminorm r w' v' f ≤ C * ∑ p ∈ s, seminorm r (p.1.map b) (p.2.map b) f := by
    obtain ⟨s, C, hC, hs⟩ := h
    refine ⟨Finset.univ.biUnion fun i ↦ s.image (σ i), ∑ i, ‖x i‖ * (C * s.card),
      Finset.sum_nonneg fun i _ ↦ by positivity, fun r f ↦ ?_⟩
    rw [hp, hT, Finset.sum_mul]
    refine (Finset.map_sum_le_sum (seminorm r w v) _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hx : seminorm r w v (x i • T' i f) = ‖x i‖ * seminorm r w v (T' i f) := by
      rw [← Complex.coe_smul, map_smul_eq_mul, Complex.norm_real]
    rw [hx, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hs r _).trans (mul_le_mul_of_nonneg_left ?_ hC))
      (norm_nonneg _)
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun p hp' ↦ ?_
    rw [hσ]
    exact Finset.single_le_sum
      (f := fun p : List ι × List ι ↦ seminorm r (p.1.map b) (p.2.map b) f)
      (fun _ _ ↦ apply_nonneg _ _)
      (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hp'⟩)
  induction w using List.reverseRecOn with
  | nil =>
    induction v using List.reverseRecOn with
    | nil => exact ⟨{([], [])}, 1, zero_le_one, fun r f ↦ by simp⟩
    | append_singleton v X ih =>
      exact step (σ := fun i p ↦ (p.1, p.2 ++ [i])) (rightDeriv_eq_sum_basis b X)
        (fun r f ↦ (seminorm_rightDeriv r _ _ X f).symm)
        (fun r i p f ↦ by simp [seminorm_rightDeriv]) ih
  | append_singleton w X ih =>
    exact step (σ := fun i p ↦ (p.1 ++ [i], p.2)) (leftDeriv_eq_sum_basis b X)
      (fun r f ↦ (seminorm_leftDeriv r _ _ X f).symm)
      (fun r i p f ↦ by simp [seminorm_leftDeriv]) ih

omit [Fintype ι] in
/-- **Basis words suffice.** For a finite basis `b` of the Lie algebra, the Schwartz seminorms along
pairs of words in `b` define the topology of the space of Schwartz functions. -/
theorem withSeminorms_basis [Finite ι] :
    WithSeminorms fun i : ℕ × List ι × List ι ↦
      (seminorm i.1 (i.2.1.map b) (i.2.2.map b) : Seminorm ℂ (LieSchwartzFunction I H)) := by
  have := Fintype.ofFinite ι
  refine (withSeminorms I H).congr
    (Seminorm.IsBounded.of_real fun i ↦ ⟨{(i.1, i.2.1.map b, i.2.2.map b)}, 1, fun f ↦ by simp⟩)
    (Seminorm.IsBounded.of_real fun i ↦ ?_)
  obtain ⟨s, C, hC, h⟩ := exists_seminorm_le_basis (H := H) b i.2.1 i.2.2
  refine ⟨s.map ⟨fun p ↦ (i.1, p), Prod.mk_right_injective i.1⟩, C * s.card, fun f ↦ ?_⟩
  rw [seminormFamily_apply]
  refine (h i.1 f).trans ?_
  rw [mul_assoc, ← nsmul_eq_mul (s.card)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ _ fun p hp ↦ ?_) hC
  exact Seminorm.le_finset_sup_apply (p := fun i : ℕ × List ι × List ι ↦
      (seminorm i.1 (i.2.1.map b) (i.2.2.map b) : Seminorm ℂ (LieSchwartzFunction I H))) (x := f)
    (i := (i.1, p)) (Finset.mem_map_of_mem _ hp)

end Basis

variable [FiniteDimensional ℝ E]

instance instFirstCountableTopology : FirstCountableTopology (LieSchwartzFunction I H) :=
  have := FiniteDimensional.completeSpace ℝ E
  (withSeminorms_basis (H := H)
    (Module.finBasis ℝ (GroupLieAlgebra I G))).firstCountableTopology

/-- **The space of Schwartz functions is metrizable**: its topology is that of countably many
seminorms, and it is Hausdorff. -/
instance instMetrizableSpace : MetrizableSpace (LieSchwartzFunction I H) :=
  IsTopologicalAddGroup.metrizableSpace _

/-! ### Completeness -/

section Complete

variable {u : ℕ → LieSchwartzFunction I H} {h : G → ℂ}

/-- `h` is a smooth function to which the sequence `u` converges pointwise together with its first
left derivatives. -/
private structure IsSmoothLimit (u : ℕ → LieSchwartzFunction I H) (h : G → ℂ) : Prop where
  contMDiff : ContMDiff I 𝓘(ℝ, ℂ) ∞ h
  tendsto (g : G) : Tendsto (fun n ↦ u n g) atTop (𝓝 (h g))
  tendsto_leftDeriv (X : GroupLieAlgebra I G) (g : G) :
    Tendsto (fun n ↦ frameDeriv I mulRightInvariantVectorField X (u n) g) atTop
      (𝓝 (frameDeriv I mulRightInvariantVectorField X h g))

/-- A Cauchy sequence of Schwartz functions has a smooth limit. -/
private theorem exists_isSmoothLimit [I.Boundaryless] (hu : CauchySeq u) :
    ∃ h, IsSmoothLimit u h := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  let b := Module.finBasis ℝ (GroupLieAlgebra I G)
  have hcoe (w : List (Fin (Module.finrank ℝ (GroupLieAlgebra I G)))) (f : G → ℂ) :
      frameDerivWord I (fun j ↦ mulRightInvariantVectorField (b j)) w f =
        invariantDeriv (w.map b) [] f := by
    induction w with
    | nil => simp
    | cons j w ih =>
      rw [frameDerivWord_cons, ih, List.map_cons, invariantDeriv_cons_left]
      exact funext fun g ↦ by rw [frameDeriv_apply, frameDeriv_apply]
  obtain ⟨h, hh, hlim⟩ := (isLocalFrameOn_mulRightInvariantVectorField b)
    |>.exists_contMDiff_tendstoUniformlyOn_frameDerivWord (l := atTop) (f := fun n ↦ u n)
      (fun n ↦ (u n).contMDiff) fun w K _ ↦ Metric.uniformCauchySeqOn_iff.2 fun ε hε ↦ by
        obtain ⟨N, hN⟩ := (withSeminorms I H).cauchySeq_iff.1 hu (0, w.map b, []) ε hε
        refine ⟨N, fun m hm n hn g _ ↦ lt_of_le_of_lt ?_ (hN m hm n hn)⟩
        have hle := le_seminorm 0 (w.map b) [] (u m - u n) g
        rw [FunLike.coe_sub, invariantDeriv_sub (u m).contMDiff _ _ (u n).contMDiff] at hle
        simpa [hcoe, dist_eq_norm] using hle
  have hpt (w : List (Fin (Module.finrank ℝ (GroupLieAlgebra I G)))) (g : G) :
      Tendsto (fun n ↦ frameDerivWord I (fun j ↦ mulRightInvariantVectorField (b j)) w (u n) g)
        atTop (𝓝 (frameDerivWord I (fun j ↦ mulRightInvariantVectorField (b j)) w h g)) :=
    (hlim w {g} isCompact_singleton).tendsto_at (mem_singleton g)
  refine ⟨h, hh, fun g ↦ by simpa using hpt [] g, fun X g ↦ ?_⟩
  simp only [frameDeriv_mulRightInvariantVectorField_eq_sum b X]
  exact tendsto_finsetSum _ fun i _ ↦ (by simpa [frameDeriv_apply] using hpt [i] g :
    Tendsto (fun n ↦ frameDeriv I mulRightInvariantVectorField (b i) (u n) g) atTop
      (𝓝 (frameDeriv I mulRightInvariantVectorField (b i) h g))).const_smul _

/-- The left derivatives of a Cauchy sequence have the left derivative of the limit as their smooth
limit. -/
private theorem IsSmoothLimit.leftDeriv [CompleteSpace E] [I.Boundaryless] (hu : CauchySeq u)
    (hh : IsSmoothLimit u h) (X : GroupLieAlgebra I G) :
    IsSmoothLimit (fun n ↦ leftDeriv X (u n)) (frameDeriv I mulRightInvariantVectorField X h) := by
  obtain ⟨h', hh'⟩ := exists_isSmoothLimit
    ((LieSchwartzFunction.leftDeriv (H := H) X).uniformContinuous.comp_cauchySeq hu)
  have e : frameDeriv I mulRightInvariantVectorField X h = h' := funext fun g ↦
    tendsto_nhds_unique (by simpa only [comp_apply, coe_leftDeriv] using hh.tendsto_leftDeriv X g)
      (hh'.tendsto g)
  rw [e]
  exact hh'

/-- The right derivatives of a Cauchy sequence have the right derivative of the limit as their
smooth limit, since a right derivative at `g` is a left derivative at `g`. -/
private theorem IsSmoothLimit.rightDeriv [I.Boundaryless] (hu : CauchySeq u)
    (hh : IsSmoothLimit u h) (X : GroupLieAlgebra I G) :
    IsSmoothLimit (fun n ↦ rightDeriv X (u n)) (frameDeriv I mulInvariantVectorField X h) := by
  obtain ⟨h', hh'⟩ := exists_isSmoothLimit
    ((LieSchwartzFunction.rightDeriv (H := H) X).uniformContinuous.comp_cauchySeq hu)
  have hg (f : G → ℂ) (g : G) : frameDeriv I mulInvariantVectorField X f g =
      frameDeriv I mulRightInvariantVectorField (adjointContinuousLinearMap (I := I) g X) f g := by
    rw [frameDeriv_apply, frameDeriv_apply,
      mulInvariantVectorField_eq_mulRightInvariantVectorField_adjoint]
  have e : frameDeriv I mulInvariantVectorField X h = h' := funext fun g ↦ by
    refine tendsto_nhds_unique ?_ (hh'.tendsto g)
    simpa only [comp_apply, coe_rightDeriv, hg] using
      hh.tendsto_leftDeriv (adjointContinuousLinearMap (I := I) g X) g
  rw [e]
  exact hh'

/-- All iterated invariant derivatives of a Cauchy sequence converge pointwise to those of its
smooth limit. -/
private theorem IsSmoothLimit.tendsto_invariantDeriv [CompleteSpace E] [I.Boundaryless]
    (hu : CauchySeq u) (hh : IsSmoothLimit u h) (w v : List (GroupLieAlgebra I G)) (g : G) :
    Tendsto (fun n ↦ invariantDeriv w v (u n) g) atTop (𝓝 (invariantDeriv w v h g)) := by
  induction w using List.reverseRecOn generalizing u h with
  | nil =>
    induction v using List.reverseRecOn generalizing u h with
    | nil => simpa using hh.tendsto g
    | append_singleton v X ih =>
      simpa only [comp_apply, coe_rightDeriv, invariantDeriv_rightDeriv] using
        ih ((LieSchwartzFunction.rightDeriv (H := H) X).uniformContinuous.comp_cauchySeq hu)
          (hh.rightDeriv hu X)
  | append_singleton w X ih =>
    simpa only [comp_apply, coe_leftDeriv, invariantDeriv_leftDeriv (u _).contMDiff,
      invariantDeriv_leftDeriv hh.contMDiff] using
      ih ((LieSchwartzFunction.leftDeriv (H := H) X).uniformContinuous.comp_cauchySeq hu)
        (hh.leftDeriv hu X)

end Complete

/-- **The space of Schwartz functions is complete.** With `instLocallyConvexSpace` and
`instMetrizableSpace`, this says that it is a Fréchet space. -/
instance instCompleteSpace [I.Boundaryless] : CompleteSpace (LieSchwartzFunction I H) := by
  have := FiniteDimensional.completeSpace ℝ E
  have : (uniformity (LieSchwartzFunction I H)).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  refine UniformSpace.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨h, hh⟩ := exists_isSmoothLimit hu
  -- The Schwartz estimates for differences of the sequence pass to the pointwise limit.
  have key (r : ℕ) (w v : List (GroupLieAlgebra I G)) {ε : ℝ} (hε : 0 < ε) :
      ∃ N, ∀ n ≥ N, ∀ g, H g ^ r * ‖invariantDeriv w v (u n) g - invariantDeriv w v h g‖ ≤ ε := by
    obtain ⟨N, hN⟩ := (withSeminorms I H).cauchySeq_iff.1 hu (r, w, v) ε hε
    refine ⟨N, fun n hn g ↦ le_of_tendsto
      (((tendsto_const_nhds.sub (hh.tendsto_invariantDeriv hu w v g)).norm).const_mul (H g ^ r))
      (eventually_atTop.2 ⟨N, fun m hm ↦ ?_⟩)⟩
    have hle := le_seminorm r w v (u n - u m) g
    rw [FunLike.coe_sub, invariantDeriv_sub (u n).contMDiff _ _ (u m).contMDiff] at hle
    have hlt := hN n hn m hm
    rw [seminormFamily_apply] at hlt
    exact hle.trans hlt.le
  have hmem : (⟨h, hh.contMDiff⟩ : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) ∈ schwartzSubmodule I H := by
    refine mem_schwartzSubmodule.2 fun r w v ↦ ?_
    obtain ⟨N, hN⟩ := key r w v one_pos
    refine ⟨seminorm r w v (u N) + 1, fun g ↦ ?_⟩
    calc H g ^ r * ‖invariantDeriv w v h g‖
        ≤ H g ^ r * (‖invariantDeriv w v (u N) g‖ +
            ‖invariantDeriv w v (u N) g - invariantDeriv w v h g‖) :=
          mul_le_mul_of_nonneg_left (norm_le_norm_add_norm_sub _ _) (pow_nonneg (H.nonneg g) r)
      _ ≤ seminorm r w v (u N) + 1 := by
          rw [mul_add]
          exact add_le_add (le_seminorm r w v (u N) g) (hN N le_rfl g)
  let f : LieSchwartzFunction I H := ofContMDiffMap _ hmem
  have hf : ⇑f = h := coe_ofContMDiffMap _ hmem
  refine ⟨f, ((withSeminorms I H).tendsto_nhds _ _).2 fun i ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := key i.1 i.2.1 i.2.2 (half_pos hε)
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [seminormFamily_apply]
  refine lt_of_le_of_lt ((seminorm_le_iff _ _ _ _).2 fun g ↦ ?_) (half_lt_self hε)
  rw [FunLike.coe_sub, invariantDeriv_sub (u n).contMDiff _ _ f.contMDiff, Pi.sub_apply, hf]
  exact hN n hn g

end LieSchwartzFunction

end TauCeti
