/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Dual.Functoriality
public import TauCeti.Analysis.Normed.Operator.RBounded.Basic
import TauCeti.Analysis.Normed.Module.Dual.LocalReflexivity
import TauCeti.Probability.RandomSums.Duality
import TauCeti.Probability.RandomSums.Norm.Dual
import TauCeti.Probability.RandomSums.Norm.Map
import TauCeti.Topology.Instances.ENNReal

/-!
# Duality of family bounds

For a family `S` of bounded operators `X → Y`, let `TauCeti.RBounded.adjoints S` be the family of
the adjoints `Y⋆ → X⋆`, `y ↦ y ∘ T`, of the operators `T ∈ S`. This file compares the bounds
`TauCeti.RBounded.familyBound ν p q` of the two families.

* `TauCeti.RBounded.familyBound_adjoints_adjoints`: a family and its family of biadjoints have the
  same bound, for every coefficient law `ν` and all moments `p` and `q`.
* `TauCeti.RBounded.familyBound_adjoints_le_mul` and
  `TauCeti.RBounded.familyBound_le_mul_adjoints`: let `p, p'` and `q, q'` be conjugate exponents.
  Then the bound of `adjoints S` from moment `p'` to moment `q'` is at most `K` times the bound of
  `S` from moment `q` to moment `p`, and conversely, for possibly different constants `K`. The law
  `ν` is a centred conjugation invariant probability law with second absolute moment one and finite
  moments of the conjugate orders involved.
* `MeasureTheory.Measure.IsUnitLaw.familyBound_adjoints_le_mul` and
  `MeasureTheory.Measure.IsUnitLaw.familyBound_le_mul_adjoints`: the same for unit probability
  laws, such as real signs or uniform complex phases, where all moment assumptions hold.

The constant `K` is a constant of the space alone. In the first estimate it bounds, uniformly over
all finite tuples `x` in `X`, the random norm of `x` at moment `q` by the supremum of
`‖∑ i, gᵢ (xᵢ)‖` over all tuples `g` in `X⋆` of random norm at most one at moment `q'`. In the
second estimate `Y` and the moment `p` take the place of `X` and `q`. For unit laws and
`1 < q < ∞`, the spaces admitting a finite `K` are the K-convex spaces. The factor cannot be
dropped: the functionals in the unit ball of the dual of `ℓ¹` are an R-bounded family, since `ℓ¹`
has cotype two, but their adjoints `𝕜 → ℓ∞` are not, since `ℓ∞` does not have type two. No
completeness is assumed.

## Implementation notes

For the biadjoints, finitely many functionals on `Y` almost norm the outputs of a finite test
(`MeasureTheory.Measure.exists_finset_lawNorm_le_ofReal_mul`), and the principle of local
reflexivity replaces the inputs in `X⋆⋆` by vectors of `X` with the same pairings and almost the
same random norm. The first dual estimate needs a bound for the random norms of tuples in `X⋆` by
testing against `X`, while `K` tests tuples in `X` against `X⋆`; the bipolar theorem passes from
one to the other (`MeasureTheory.Measure.lawNorm_strongDual_le_mul`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.4 and 8.4.1–8.4.3, pp. 211–213.
-/

public section

open ContinuousLinearMap (precompLinearIsometry precompLinearIsometry_apply)
open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace TauCeti.RBounded

variable {𝕜 : Type*} [RCLike 𝕜] {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-! ### Families of adjoints -/

section Adjoints

variable {T : X →L[𝕜] Y} {S S' : Set (X →L[𝕜] Y)}

/-- The family of adjoints `y ↦ y ∘ T` of the operators `T` in `S`, as operators between the
strong duals over the scalar field. -/
def adjoints (S : Set (X →L[𝕜] Y)) : Set (StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X) :=
  precompLinearIsometry '' S

/-- The members of the family of adjoints are the adjoints of the members of the family. -/
theorem mem_adjoints_iff {G : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X} :
    G ∈ adjoints S ↔ ∃ T ∈ S, ContinuousLinearMap.precomp 𝕜 T = G := by
  simp [adjoints]

/-- The adjoints of an indexed family of operators. -/
@[simp]
theorem adjoints_range {ι : Type*} (F : ι → X →L[𝕜] Y) :
    adjoints (range F) = range fun i ↦ ContinuousLinearMap.precomp 𝕜 (F i) := by
  ext G
  simp [mem_adjoints_iff]

/-- An operator belongs to a family exactly when its adjoint belongs to the family of
adjoints. -/
@[simp]
theorem precomp_mem_adjoints : ContinuousLinearMap.precomp 𝕜 T ∈ adjoints S ↔ T ∈ S := by
  rw [← precompLinearIsometry_apply]
  exact (LinearIsometry.isometry precompLinearIsometry).injective.mem_set_image

/-- Taking adjoints of families is monotone. -/
@[gcongr]
theorem adjoints_mono (h : S ⊆ S') : adjoints S ⊆ adjoints S' := image_mono h

end Adjoints

/-! ### Biadjoints -/

section Biadjoint

variable [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜] {ν : Measure 𝕜}

/-- The canonical embedding into the bidual preserves random norms. -/
private theorem lawNorm_inclusionInDoubleDual {ι : Type*} [Fintype ι] (x : ι → X) (q : ℝ≥0∞) :
    lawNorm ν q (fun i ↦ NormedSpace.inclusionInDoubleDual 𝕜 X (x i)) = lawNorm ν q x := by
  have hLi : ⇑(NormedSpace.inclusionInDoubleDualLi 𝕜 (E := X)) =
      NormedSpace.inclusionInDoubleDual 𝕜 X := rfl
  rw [← hLi]
  exact LinearIsometry.lawNorm_comp (𝕜 := 𝕜) (F := StrongDual 𝕜 (StrongDual 𝕜 X))
    (NormedSpace.inclusionInDoubleDualLi 𝕜) x

/-- A finite test of the biadjoints `w i` of operators `T i` is controlled, up to a factor
arbitrarily close to one, by a test of the operators `T i` themselves. -/
private theorem exists_lawNorm_biadjoint_le {k : ℕ} (T : Fin k → X →L[𝕜] Y)
    (z : Fin k → StrongDual 𝕜 (StrongDual 𝕜 X)) {w : Fin k → StrongDual 𝕜 (StrongDual 𝕜 Y)}
    (hw : ∀ i e, w i e = z i (e.comp (T i))) {ε : ℝ} (hε : 0 < ε) (ν : Measure 𝕜) (p q : ℝ≥0∞) :
    ∃ x : Fin k → X, lawNorm ν q x ≤ ENNReal.ofReal (1 + ε) * lawNorm ν q z ∧
      lawNorm ν p w ≤ ENNReal.ofReal (1 + ε) * lawNorm ν p (fun i ↦ T i (x i)) := by
  -- Norm the outputs by finitely many functionals on `Y`, and pull the inputs back to `X`
  -- without changing their pairings with the adjoints applied to these functionals.
  obtain ⟨t, ht, htA⟩ := exists_finset_lawNorm_le_ofReal_mul w (lt_add_of_pos_right 1 hε)
  let G : Submodule 𝕜 (StrongDual 𝕜 X) :=
    Submodule.span 𝕜 (range fun e : Fin k × t ↦ (e.2 : StrongDual 𝕜 Y).comp (T e.1))
  have : FiniteDimensional 𝕜 G := .span_of_finite 𝕜 (finite_range _)
  obtain ⟨x, hxG, hx⟩ := exists_forall_mem_apply_eq_and_norm_sum_smul_le z G hε
  refine ⟨x, ?_, (htA ν p).trans ?_⟩
  · refine lawNorm_le_ofReal_mul_of_forall_norm_sum_le (fun c ↦ ?_) ν q
    exact (hx c).2
  gcongr
  have hval (i : Fin k) (e : t) :
      w i e = NormedSpace.inclusionInDoubleDual 𝕜 Y (T i (x i)) (e : StrongDual 𝕜 Y) :=
    (hw i e).trans (hxG i _ (Submodule.subset_span ⟨(i, e), rfl⟩)).symm
  simp only [hval]
  exact (lawNorm_apply_finset_le ν p _ ht).trans_eq (lawNorm_inclusionInDoubleDual _ p)

/-- A family of operators and the family of their biadjoints `X⋆⋆ → Y⋆⋆` have the same bound, for
every coefficient law and all input and output moments. -/
theorem familyBound_adjoints_adjoints (p q : ℝ≥0∞) (S : Set (X →L[𝕜] Y)) :
    familyBound ν p q (adjoints (adjoints S)) = familyBound ν p q S := by
  refine le_antisymm ?_ ?_
  · rcases eq_or_ne (familyBound ν p q S) ∞ with hS | hS
    · exact hS ▸ le_top
    refine familyBound_le_of_forall_of_ne_top fun k U hU z hz ↦ ?_
    choose _ hV hVU using hU
    choose T hT hTV using hV
    obtain rfl := funext hTV
    obtain rfl := funext hVU
    refine ENNReal.le_of_forall_one_lt_le_ofReal_pow_mul 2 fun A hA ↦ ?_
    obtain ⟨ε, hε, rfl⟩ : ∃ ε : ℝ, 0 < ε ∧ 1 + ε = A := ⟨A - 1, by linarith, by ring⟩
    obtain ⟨x, hxz, hTx⟩ := exists_lawNorm_biadjoint_le T z
      (w := fun i ↦ precompLinearIsometry (precompLinearIsometry (T i)) (z i))
      (fun i e ↦ by simp) hε ν p q
    have hx : lawNorm ν q x ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hz) hxz
    calc _ ≤ ENNReal.ofReal (1 + ε) * lawNorm ν p (fun i ↦ T i (x i)) := hTx
      _ ≤ ENNReal.ofReal (1 + ε) *
            (familyBound ν p q S * (ENNReal.ofReal (1 + ε) * lawNorm ν q z)) := by
          gcongr
          exact (lawNorm_le_familyBound_mul hS hT hx).trans (by gcongr)
      _ = _ := by ring
  · rw [familyBound_def (S := S)]
    refine iSup_le fun k ↦ iSup_le fun T ↦ iSup_le fun hT ↦ iSup_le fun x ↦ ?_
    rw [← lawNorm_inclusionInDoubleDual x, ← lawNorm_inclusionInDoubleDual fun i ↦ T i (x i)]
    have hJ (i : Fin k) : NormedSpace.inclusionInDoubleDual 𝕜 Y (T i (x i)) =
        precompLinearIsometry (precompLinearIsometry (T i))
          (NormedSpace.inclusionInDoubleDual 𝕜 X (x i)) := by
      ext e
      simp
    simp only [hJ]
    exact div_le_familyBound (S := adjoints (adjoints S))
      (fun i ↦ mem_image_of_mem _ (mem_image_of_mem _ (hT i))) _

end Biadjoint

/-! ### Adjoints -/

section Adjoint

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] {ν : Measure 𝕜} [IsProbabilityMeasure ν]
  {p p' q q' K : ℝ≥0∞} {S : Set (X →L[𝕜] Y)}

/-- The Hölder pairing of finite random sums for a conjugation invariant law, with respect to any
Borel σ-algebra on `𝕜`. -/
private theorem enorm_sum_apply_le [q.HolderConjugate q'] (hstar : ν.map star = ν)
    (hmean : ∫ z, z ∂ν = 0) (hsecond : ∫ z, ‖z‖ ^ 2 ∂ν = 1) (hq : MemLp id q ν)
    (hq' : MemLp id q' ν) {k : ℕ} (f : Fin k → StrongDual 𝕜 X) (x : Fin k → X) :
    ‖∑ i, f i (x i)‖ₑ ≤ lawNorm ν q' f * lawNorm ν q x := by
  obtain rfl : ‹MeasurableSpace 𝕜› = RCLike.measurableSpace := BorelSpace.measurable_eq
  simpa only [hstar] using hq.enorm_sum_apply_le_lawNorm_mul hq' hmean hsecond f x

/-- **Dual estimate for the adjoints.** Let `p, p'` and `q, q'` be conjugate exponents, and let
`K` bound the random norm at moment `q` of every finite tuple `x` in `X` by the supremum of
`‖∑ i, gᵢ (xᵢ)‖` over the tuples `g` in `X⋆` of random norm at most one at moment `q'`. Then the
bound of the adjoints of `S`, with output moment `q'` and input moment `p'`, is at most `K` times
the bound of `S`, with output moment `p` and input moment `q`. The coefficient law is a centred
conjugation invariant probability law with second absolute moment one and finite moments of the
four orders. -/
theorem familyBound_adjoints_le_mul [p.HolderConjugate p'] [q.HolderConjugate q']
    (hstar : ν.map star = ν) (hmean : ∫ z, z ∂ν = 0) (hsecond : ∫ z, ‖z‖ ^ 2 ∂ν = 1)
    (hp : MemLp id p ν) (hp' : MemLp id p' ν) (hq : MemLp id q ν) (hq' : MemLp id q' ν)
    (hK : ∀ (k : ℕ) (x : Fin k → X), lawNorm ν q x ≤
      K * ⨆ (g : Fin k → StrongDual 𝕜 X) (_ : lawNorm ν q' g ≤ 1), ‖∑ i, g i (x i)‖ₑ) :
    familyBound ν q' p' (adjoints S) ≤ K * familyBound ν p q S := by
  rcases eq_or_ne (K * familyBound ν p q S) ∞ with hKS | hKS
  · exact hKS ▸ le_top
  have hq'1 : 1 ≤ q' := ENNReal.HolderConjugate.one_le q' q
  refine familyBound_le_of_forall fun k U hU y ↦ ?_
  choose T hT hTU using hU
  obtain rfl := funext hTU
  rcases eq_or_ne K 0 with rfl | hK0
  · -- The norming constant vanishes only if all random norms do.
    refine (lawNorm_strongDual_le_mul (C := 0) hq'1 (hK k) fun x ↦ ?_).trans (by simp)
    have hx : lawNorm ν q x = 0 := by simpa using hK k x
    simpa [hx] using enorm_sum_apply_le hstar hmean hsecond hq hq'
      (fun i ↦ precompLinearIsometry (T i) (y i)) x
  have hS : familyBound ν p q S ≠ ∞ := fun h ↦ hKS (by rw [h, ENNReal.mul_top hK0])
  rw [mul_assoc]
  refine lawNorm_strongDual_le_mul hq'1 (hK k) fun x ↦ ?_
  calc ‖∑ i, precompLinearIsometry (T i) (y i) (x i)‖ₑ
      ≤ lawNorm ν p' y * lawNorm ν p (fun i ↦ T i (x i)) := by
        simpa using enorm_sum_apply_le hstar hmean hsecond hp hp' y fun i ↦ T i (x i)
    _ ≤ lawNorm ν p' y * (familyBound ν p q S * lawNorm ν q x) := by
        gcongr
        exact lawNorm_le_familyBound_mul hS hT (hq.lawNorm_ne_top x)
    _ = _ := by ring

/-- **Dual estimate for the original family.** Let `q, q'` be conjugate exponents, and let `K`
bound the random norm at moment `p` of every finite tuple `y` in `Y` by the supremum of
`‖∑ i, gᵢ (yᵢ)‖` over the tuples `g` in `Y⋆` of random norm at most one at moment `p'`. Then the
bound of `S`, with output moment `p` and input moment `q`, is at most `K` times the bound of the
adjoints of `S`, with output moment `q'` and input moment `p'`. The coefficient law is a centred
conjugation invariant probability law with second absolute moment one and finite moments of the
orders `q` and `q'`. -/
theorem familyBound_le_mul_adjoints [q.HolderConjugate q']
    (hstar : ν.map star = ν) (hmean : ∫ z, z ∂ν = 0) (hsecond : ∫ z, ‖z‖ ^ 2 ∂ν = 1)
    (hq : MemLp id q ν) (hq' : MemLp id q' ν)
    (hK : ∀ (k : ℕ) (y : Fin k → Y), lawNorm ν p y ≤
      K * ⨆ (g : Fin k → StrongDual 𝕜 Y) (_ : lawNorm ν p' g ≤ 1), ‖∑ i, g i (y i)‖ₑ) :
    familyBound ν p q S ≤ K * familyBound ν q' p' (adjoints S) := by
  rcases eq_or_ne K 0 with rfl | hK0
  · refine familyBound_le_of_forall fun k T _ x ↦ (hK k _).trans (by simp)
  rcases eq_or_ne (familyBound ν q' p' (adjoints S)) ∞ with hS | hS
  · rw [hS, ENNReal.mul_top hK0]
    exact le_top
  refine familyBound_le_of_forall fun k T hT x ↦ (hK k _).trans ?_
  rw [mul_assoc]
  gcongr
  refine iSup₂_le fun g hg ↦ ?_
  calc ‖∑ i, g i (T i (x i))‖ₑ
      ≤ lawNorm ν q' (fun i ↦ precompLinearIsometry (T i) (g i)) * lawNorm ν q x := by
        simpa using enorm_sum_apply_le hstar hmean hsecond hq hq'
          (fun i ↦ precompLinearIsometry (T i) (g i)) x
    _ ≤ familyBound ν q' p' (adjoints S) * lawNorm ν q x := by
        gcongr
        refine (lawNorm_le_familyBound_mul hS (fun i ↦ mem_image_of_mem _ (hT i))
          (ne_top_of_le_ne_top ENNReal.one_ne_top hg)).trans ?_
        exact mul_le_of_le_one_right' hg

/-- **Dual estimate for the adjoints, for unit laws.** For independent real signs or uniform
complex phases, conjugate exponents `p, p'` and `q, q'`, and a constant `K` bounding the random
norm at moment `q` of every finite tuple `x` in `X` by the supremum of `‖∑ i, gᵢ (xᵢ)‖` over the
tuples `g` in `X⋆` of random norm at most one at moment `q'`, the bound of the adjoints of `S`,
with output moment `q'` and input moment `p'`, is at most `K` times the bound of `S`, with output
moment `p` and input moment `q`. -/
theorem _root_.MeasureTheory.Measure.IsUnitLaw.familyBound_adjoints_le_mul
    [p.HolderConjugate p'] [q.HolderConjugate q'] (hν : IsUnitLaw ν)
    (hK : ∀ (k : ℕ) (x : Fin k → X), lawNorm ν q x ≤
      K * ⨆ (g : Fin k → StrongDual 𝕜 X) (_ : lawNorm ν q' g ≤ 1), ‖∑ i, g i (x i)‖ₑ) :
    familyBound ν q' p' (adjoints S) ≤ K * familyBound ν p q S :=
  RBounded.familyBound_adjoints_le_mul hν.map_star_eq hν.integral_id hν.integral_norm_sq
    (hν.memLp_id p) (hν.memLp_id p') (hν.memLp_id q) (hν.memLp_id q') hK

/-- **Dual estimate for the original family, for unit laws.** For independent real signs or
uniform complex phases, conjugate exponents `q, q'`, and a constant `K` bounding the random norm at
moment `p` of every finite tuple `y` in `Y` by the supremum of `‖∑ i, gᵢ (yᵢ)‖` over the tuples `g`
in `Y⋆` of random norm at most one at moment `p'`, the bound of `S`, with output moment `p` and
input moment `q`, is at most `K` times the bound of the adjoints of `S`, with output moment `q'`
and input moment `p'`. -/
theorem _root_.MeasureTheory.Measure.IsUnitLaw.familyBound_le_mul_adjoints
    [q.HolderConjugate q'] (hν : IsUnitLaw ν)
    (hK : ∀ (k : ℕ) (y : Fin k → Y), lawNorm ν p y ≤
      K * ⨆ (g : Fin k → StrongDual 𝕜 Y) (_ : lawNorm ν p' g ≤ 1), ‖∑ i, g i (y i)‖ₑ) :
    familyBound ν p q S ≤ K * familyBound ν q' p' (adjoints S) :=
  RBounded.familyBound_le_mul_adjoints hν.map_star_eq hν.integral_id hν.integral_norm_sq
    (hν.memLp_id q) (hν.memLp_id q') hK

end Adjoint

end TauCeti.RBounded
