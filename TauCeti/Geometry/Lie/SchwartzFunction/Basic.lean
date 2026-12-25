/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Topology.Algebra.UniformFilterBasis
public import TauCeti.Geometry.Lie.InvariantVectorField.Deriv
public import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
public import TauCeti.Topology.Algebra.Group.Height

/-!
# Schwartz functions on a Lie group relative to a height

Let `G` be a real Lie group with Lie algebra `𝔤 = GroupLieAlgebra I G`, and let `H` be a height on
`G` (`TauCeti.GroupHeight`). A smooth function `f : G → ℂ` is a **Schwartz function** relative to
`H` if all its invariant derivatives decrease faster than every power of `H`: for every `r` and all
words `w`, `v` in `𝔤`, the function `H g ^ r * ‖L_w R_v f g‖` is bounded, where
`L_X f (g) = d/dt|₀ f (exp(tX) g)` and `R_X f (g) = d/dt|₀ f (g exp(tX))`. The space
`TauCeti.LieSchwartzFunction I H` of these functions carries the locally convex topology of the
seminorms `f ↦ sup_g H g ^ r * ‖L_w R_v f g‖` (`TauCeti.LieSchwartzFunction.seminorm`).

This is the archimedean stage of the space of rapidly decreasing functions on the adelic points of a
reductive group. For a noncompact semisimple group it is smaller than Harish-Chandra's Schwartz
space, which only asks for decay relative to the square-integrable functions.

The seminorms are indexed by pairs of words in `𝔤` rather than by pairs of elements of the
enveloping algebra; `TauCeti.Geometry.Lie.SchwartzFunction.Enveloping` proves that both families
define the same functions and the same topology.

## Main definitions

* `TauCeti.schwartzSubmodule I H`: the Schwartz functions as a subspace of the smooth functions.
* `TauCeti.LieSchwartzFunction I H`: the space of Schwartz functions, with its topology.
* `TauCeti.LieSchwartzFunction.toContMDiffMap`: the underlying smooth function, a linear map.
* `TauCeti.LieSchwartzFunction.seminorm r w v`: the seminorm `f ↦ sup_g H g ^ r * ‖L_w R_v f g‖`.
* `TauCeti.LieSchwartzFunction.codRestrict`: a semilinear map into the smooth functions with
  Schwartz values, as a semilinear map into the Schwartz functions.
* `TauCeti.LieSchwartzFunction.mkCLM`: a semilinear map into the smooth functions, all of whose
  Schwartz seminorms are bounded by continuous seminorms, as a continuous semilinear map into the
  Schwartz functions.

## Main results

* `TauCeti.LieSchwartzFunction.withSeminorms`: the topology is that of the seminorms.
* `TauCeti.LieSchwartzFunction.instT1Space`, `TauCeti.LieSchwartzFunction.instLocallyConvexSpace`:
  it is Hausdorff and locally convex.
* `TauCeti.LieSchwartzFunction.tendsto_zero`: a Schwartz function tends to zero along every filter
  along which the height tends to infinity.
* `TauCeti.LieSchwartzFunction.const_mem_schwartzSubmodule_iff`: if the height is unbounded, the
  only constant Schwartz function is zero.

## References

* J. Bernstein, B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, §2.5,
  pp. 11–12.
-/

public section

noncomputable section

open Filter Function Set Topology
open scoped ContDiff Manifold NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {H : GroupHeight G}

variable (I H) in
/-- The **Schwartz functions** on `G` relative to the height `H`, as a subspace of the smooth
functions: `H g ^ r * ‖L_w R_v f g‖` is bounded for every `r` and all words `w`, `v` in the Lie
algebra. -/
def schwartzSubmodule : Submodule ℂ C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ where
  carrier := {f | ∀ (r : ℕ) (w v : List (GroupLieAlgebra I G)),
    ∃ C : ℝ, ∀ g, H g ^ r * ‖invariantDeriv w v f g‖ ≤ C}
  add_mem' {f f'} hf hf' r w v := by
    obtain ⟨C, hC⟩ := hf r w v
    obtain ⟨C', hC'⟩ := hf' r w v
    refine ⟨C + C', fun g ↦ ?_⟩
    rw [ContMDiffMap.coe_add, invariantDeriv_add f.contMDiff w v f'.contMDiff]
    calc H g ^ r * ‖invariantDeriv w v f g + invariantDeriv w v f' g‖
        ≤ H g ^ r * (‖invariantDeriv w v f g‖ + ‖invariantDeriv w v f' g‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg (H.nonneg g) r)
      _ ≤ C + C' := by
          rw [mul_add]
          exact add_le_add (hC g) (hC' g)
  zero_mem' r w v := by
    refine ⟨0, fun g ↦ ?_⟩
    have h := invariantDeriv_const_smul (contMDiff_const (I := I) (c := (0 : ℂ))) w v (0 : ℂ)
    simp only [zero_smul] at h
    rw [ContMDiffMap.coe_zero, h]
    simp
  smul_mem' c f hf r w v := by
    obtain ⟨C, hC⟩ := hf r w v
    refine ⟨‖c‖ * C, fun g ↦ ?_⟩
    rw [ContMDiffMap.coe_complex_smul, invariantDeriv_const_smul f.contMDiff, Pi.smul_apply,
      norm_smul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hC g) (norm_nonneg c)

theorem mem_schwartzSubmodule {f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯} :
    f ∈ schwartzSubmodule I H ↔ ∀ (r : ℕ) (w v : List (GroupLieAlgebra I G)),
      ∃ C : ℝ, ∀ g, H g ^ r * ‖invariantDeriv w v f g‖ ≤ C :=
  Iff.rfl

variable (I H) in
/-- The space of **Schwartz functions** on the Lie group `G` relative to the height `H`. It is a
type synonym for `schwartzSubmodule I H`, carrying the topology of the seminorms
`sup_g H g ^ r * ‖L_w R_v f g‖` (`TauCeti.LieSchwartzFunction.withSeminorms`). -/
def LieSchwartzFunction : Type _ :=
  schwartzSubmodule I H

namespace LieSchwartzFunction

instance instAddCommGroup : AddCommGroup (LieSchwartzFunction I H) :=
  inferInstanceAs (AddCommGroup (schwartzSubmodule I H))

instance instModuleComplex : Module ℂ (LieSchwartzFunction I H) :=
  inferInstanceAs (Module ℂ (schwartzSubmodule I H))

variable (I H) in
/-- The smooth function underlying a Schwartz function, a linear map. -/
def toContMDiffMap : LieSchwartzFunction I H →ₗ[ℂ] C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ :=
  (schwartzSubmodule I H).subtype

theorem toContMDiffMap_injective : Injective (toContMDiffMap I H) :=
  (schwartzSubmodule I H).injective_subtype

theorem toContMDiffMap_mem (f : LieSchwartzFunction I H) :
    toContMDiffMap I H f ∈ schwartzSubmodule I H :=
  -- `LieSchwartzFunction I H` is by definition `schwartzSubmodule I H`.
  (show schwartzSubmodule I H from f).property

/-- The Schwartz function given by a smooth function in `schwartzSubmodule I H`. -/
def ofContMDiffMap (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) (hf : f ∈ schwartzSubmodule I H) :
    LieSchwartzFunction I H :=
  (⟨f, hf⟩ : schwartzSubmodule I H)

@[simp]
theorem toContMDiffMap_ofContMDiffMap (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯)
    (hf : f ∈ schwartzSubmodule I H) : toContMDiffMap I H (ofContMDiffMap f hf) = f :=
  (rfl)

@[simp]
theorem ofContMDiffMap_toContMDiffMap (f : LieSchwartzFunction I H) :
    ofContMDiffMap (toContMDiffMap I H f) (toContMDiffMap_mem f) = f :=
  (rfl)

instance instFunLike : FunLike (LieSchwartzFunction I H) G ℂ where
  coe f := toContMDiffMap I H f
  coe_injective _ _ h := toContMDiffMap_injective (ContMDiffMap.coe_injective h)

@[simp]
theorem coe_toContMDiffMap (f : LieSchwartzFunction I H) : ⇑(toContMDiffMap I H f) = f :=
  (rfl)

@[simp]
theorem coe_ofContMDiffMap (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) (hf : f ∈ schwartzSubmodule I H) :
    ⇑(ofContMDiffMap f hf) = f :=
  (rfl)

@[ext]
theorem ext {f f' : LieSchwartzFunction I H} (h : ∀ g, f g = f' g) : f = f' :=
  DFunLike.ext _ _ h

/-- A Schwartz function is smooth. -/
protected theorem contMDiff (f : LieSchwartzFunction I H) : ContMDiff I 𝓘(ℝ, ℂ) ∞ f :=
  (toContMDiffMap I H f).contMDiff

/-- A Schwartz function is continuous. -/
@[fun_prop]
protected theorem continuous (f : LieSchwartzFunction I H) : Continuous f :=
  f.contMDiff.continuous

instance instIsZeroApply : IsZeroApply (LieSchwartzFunction I H) where
  zero_apply _ := rfl

instance instIsAddApply : IsAddApply (LieSchwartzFunction I H) where
  add_apply _ _ _ := rfl

instance instIsNegApply : IsNegApply (LieSchwartzFunction I H) where
  neg_apply _ _ := rfl

instance instIsSubApply : IsSubApply (LieSchwartzFunction I H) where
  sub_apply _ _ _ := rfl

instance instIsSMulApplyComplex : IsSMulApply ℂ (LieSchwartzFunction I H) where
  smul_apply _ _ _ := ContMDiffMap.complex_smul_apply _ _ _

/-! ### The seminorms -/

/-- For a Schwartz function `f`, the functions `H g ^ r * ‖L_w R_v f g‖` are bounded. -/
theorem bddAbove_range (r : ℕ) (w v : List (GroupLieAlgebra I G)) (f : LieSchwartzFunction I H) :
    BddAbove (range fun g ↦ H g ^ r * ‖invariantDeriv w v f g‖) := by
  obtain ⟨C, hC⟩ := toContMDiffMap_mem f r w v
  exact ⟨C, forall_mem_range.2 hC⟩

/-- The **Schwartz seminorm** `f ↦ sup_g H g ^ r * ‖L_w R_v f g‖` of an exponent `r` and two words
`w`, `v` in the Lie algebra. -/
def seminorm (r : ℕ) (w v : List (GroupLieAlgebra I G)) :
    Seminorm ℂ (LieSchwartzFunction I H) :=
  .of (fun f ↦ ⨆ g, H g ^ r * ‖invariantDeriv w v f g‖)
    (fun f f' ↦ ciSup_le fun g ↦ by
      rw [FunLike.coe_add, invariantDeriv_add f.contMDiff w v f'.contMDiff, Pi.add_apply]
      calc H g ^ r * ‖invariantDeriv w v f g + invariantDeriv w v f' g‖
          ≤ H g ^ r * ‖invariantDeriv w v f g‖ + H g ^ r * ‖invariantDeriv w v f' g‖ := by
            rw [← mul_add]
            exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg (H.nonneg g) r)
        _ ≤ _ := add_le_add (le_ciSup (bddAbove_range r w v f) g)
            (le_ciSup (bddAbove_range r w v f') g))
    (fun c f ↦ by
      rw [Real.mul_iSup_of_nonneg (norm_nonneg c)]
      refine iSup_congr fun g ↦ ?_
      rw [FunLike.coe_smul, invariantDeriv_const_smul f.contMDiff, Pi.smul_apply, norm_smul,
        mul_left_comm])

theorem seminorm_apply (r : ℕ) (w v : List (GroupLieAlgebra I G))
    (f : LieSchwartzFunction I H) :
    seminorm r w v f = ⨆ g, H g ^ r * ‖invariantDeriv w v f g‖ :=
  (rfl)

theorem le_seminorm (r : ℕ) (w v : List (GroupLieAlgebra I G)) (f : LieSchwartzFunction I H)
    (g : G) : H g ^ r * ‖invariantDeriv w v f g‖ ≤ seminorm r w v f :=
  le_ciSup (bddAbove_range r w v f) g

theorem seminorm_le_iff (r : ℕ) (w v : List (GroupLieAlgebra I G))
    (f : LieSchwartzFunction I H) {c : ℝ} :
    seminorm r w v f ≤ c ↔ ∀ g, H g ^ r * ‖invariantDeriv w v f g‖ ≤ c :=
  ciSup_le_iff (bddAbove_range r w v f)

/-- A Schwartz function is bounded by its zeroth-order seminorms divided by powers of the
height. -/
theorem norm_apply_le (r : ℕ) (f : LieSchwartzFunction I H) (g : G) :
    ‖f g‖ ≤ seminorm r [] [] f / H g ^ r := by
  rw [le_div_iff₀' (pow_pos (H.pos g) r)]
  simpa using le_seminorm r [] [] f g

/-! ### The topology -/

variable (I H) in
/-- The Schwartz seminorms, indexed by an exponent and two words in the Lie algebra. -/
def seminormFamily : SeminormFamily ℂ (LieSchwartzFunction I H)
    (ℕ × List (GroupLieAlgebra I G) × List (GroupLieAlgebra I G)) :=
  fun i ↦ seminorm i.1 i.2.1 i.2.2

@[simp]
theorem seminormFamily_apply
    (i : ℕ × List (GroupLieAlgebra I G) × List (GroupLieAlgebra I G)) :
    seminormFamily I H i = seminorm i.1 i.2.1 i.2.2 :=
  (rfl)

/-- The topology of the space of Schwartz functions: the topology of the Schwartz seminorms. -/
instance instTopologicalSpace : TopologicalSpace (LieSchwartzFunction I H) :=
  (seminormFamily I H).moduleFilterBasis.topology

variable (I H) in
/-- The topology of the space of Schwartz functions is induced by the Schwartz seminorms. -/
theorem withSeminorms : WithSeminorms (seminormFamily I H) :=
  ⟨rfl⟩

instance instIsTopologicalAddGroup : IsTopologicalAddGroup (LieSchwartzFunction I H) :=
  (withSeminorms I H).isTopologicalAddGroup

instance instContinuousSMul : ContinuousSMul ℂ (LieSchwartzFunction I H) :=
  (withSeminorms I H).continuousSMul

/-- The uniform structure of the space of Schwartz functions as a topological additive group. -/
instance instUniformSpace : UniformSpace (LieSchwartzFunction I H) :=
  fast_instance% (seminormFamily I H).addGroupFilterBasis.uniformSpace

instance instIsUniformAddGroup : IsUniformAddGroup (LieSchwartzFunction I H) :=
  (seminormFamily I H).addGroupFilterBasis.isUniformAddGroup

/-- The Schwartz seminorms separate points: the seminorm with `r = 0` and empty words is the
supremum norm. -/
instance instT1Space : T1Space (LieSchwartzFunction I H) :=
  (withSeminorms I H).T1_of_separating fun f hf ↦ ⟨(0, [], []), fun h0 ↦ hf <| ext fun g ↦ by
    have hg := norm_apply_le 0 f g
    rw [seminormFamily_apply] at h0
    rw [h0, zero_div] at hg
    simpa using norm_le_zero_iff.1 hg⟩

/-- **The topology of the space of Schwartz functions is locally convex.** -/
instance instLocallyConvexSpace : LocallyConvexSpace ℝ (LieSchwartzFunction I H) :=
  (withSeminorms I H).toLocallyConvexSpace

theorem continuous_seminorm (r : ℕ) (w v : List (GroupLieAlgebra I G)) :
    Continuous (seminorm r w v : Seminorm ℂ (LieSchwartzFunction I H)) :=
  (withSeminorms I H).continuous_seminorm (r, w, v)

/-- A multiple of a Schwartz seminorm is bounded by a continuous seminorm. This is the form in which
estimates by one Schwartz seminorm enter `TauCeti.LieSchwartzFunction.mkCLM`. -/
theorem exists_continuous_seminorm_ge (K : ℝ) (r : ℕ) (w v : List (GroupLieAlgebra I G)) :
    ∃ q : Seminorm ℂ (LieSchwartzFunction I H), Continuous q ∧
      ∀ f, K * seminorm r w v f ≤ q f :=
  ⟨K.toNNReal • seminorm r w v, (continuous_seminorm r w v).const_smul K.toNNReal, fun _ ↦
    mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal K) (apply_nonneg _ _)⟩

section MkCLM

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  {σ : ℂ →+* ℂ} [RingHomIsometric σ]

omit [TopologicalSpace V] [IsTopologicalAddGroup V] [RingHomIsometric σ] in
/-- A semilinear map into the smooth functions with values in `schwartzSubmodule I H`, as a
semilinear map into the Schwartz functions. -/
def codRestrict (T : V →ₛₗ[σ] C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯)
    (hT : ∀ f, T f ∈ schwartzSubmodule I H) : V →ₛₗ[σ] LieSchwartzFunction I H where
  toFun f := ofContMDiffMap (T f) (hT f)
  map_add' f f' := toContMDiffMap_injective <| by simp only [map_add, toContMDiffMap_ofContMDiffMap]
  map_smul' c f := toContMDiffMap_injective <| by
    simp only [map_smulₛₗ, toContMDiffMap_ofContMDiffMap, RingHom.id_apply]

omit [TopologicalSpace V] [IsTopologicalAddGroup V] [RingHomIsometric σ] in
@[simp]
theorem toContMDiffMap_codRestrict (T : V →ₛₗ[σ] C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯)
    (hT : ∀ f, T f ∈ schwartzSubmodule I H) (f : V) :
    toContMDiffMap I H (codRestrict T hT f) = T f :=
  (rfl)

omit [TopologicalSpace V] [IsTopologicalAddGroup V] [RingHomIsometric σ] in
@[simp]
theorem coe_codRestrict (T : V →ₛₗ[σ] C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯)
    (hT : ∀ f, T f ∈ schwartzSubmodule I H) (f : V) : ⇑(codRestrict T hT f) = T f :=
  (rfl)

/-- **Construction of continuous maps into Schwartz functions.** A semilinear map `T` from a
topological vector space into the smooth functions, such that each function
`H g ^ r * ‖L_w R_v (T f) g‖` is bounded by a continuous seminorm of `f`, takes values in the
Schwartz functions and is continuous. -/
def mkCLM (T : V →ₛₗ[σ] C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯)
    (hT : ∀ (r : ℕ) (w v : List (GroupLieAlgebra I G)), ∃ q : Seminorm ℂ V, Continuous q ∧
      ∀ f g, H g ^ r * ‖invariantDeriv w v (T f) g‖ ≤ q f) :
    V →SL[σ] LieSchwartzFunction I H where
  toLinearMap := codRestrict T fun f ↦ mem_schwartzSubmodule.2 fun r w v ↦
    let ⟨q, _, hq⟩ := hT r w v
    ⟨q f, hq f⟩
  cont := by
    refine (withSeminorms I H).continuous_of_continuous_comp _ fun i ↦ ?_
    obtain ⟨q, hq, hle⟩ := hT i.1 i.2.1 i.2.2
    exact Seminorm.continuous_of_le hq fun f ↦ (seminorm_le_iff _ _ _ _).2 (hle f)

@[simp]
theorem toContMDiffMap_mkCLM (T : V →ₛₗ[σ] C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯)
    (hT : ∀ (r : ℕ) (w v : List (GroupLieAlgebra I G)), ∃ q : Seminorm ℂ V, Continuous q ∧
      ∀ f g, H g ^ r * ‖invariantDeriv w v (T f) g‖ ≤ q f) (f : V) :
    toContMDiffMap I H (mkCLM T hT f) = T f :=
  (rfl)

@[simp]
theorem coe_mkCLM (T : V →ₛₗ[σ] C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯)
    (hT : ∀ (r : ℕ) (w v : List (GroupLieAlgebra I G)), ∃ q : Seminorm ℂ V, Continuous q ∧
      ∀ f g, H g ^ r * ‖invariantDeriv w v (T f) g‖ ≤ q f) (f : V) :
    ⇑(mkCLM T hT f) = T f :=
  (rfl)

end MkCLM

/-! ### Decay -/

/-- A Schwartz function tends to zero along every filter along which the height tends to infinity,
for instance at infinity if the height is proper. -/
theorem tendsto_zero (f : LieSchwartzFunction I H) {l : Filter G} (hl : Tendsto H l atTop) :
    Tendsto f l (𝓝 0) :=
  squeeze_zero_norm (fun g ↦ by simpa using norm_apply_le 1 f g)
    (tendsto_const_nhds.div_atTop hl)

/-- **Constants are not Schwartz functions** relative to an unbounded height, except zero. -/
theorem const_mem_schwartzSubmodule_iff (hH : ¬ BddAbove (range H)) (c : ℂ) :
    ContMDiffMap.const c ∈ schwartzSubmodule I H ↔ c = 0 := by
  refine ⟨fun hc ↦ ?_, ?_⟩
  · by_contra h0
    refine hH ⟨seminorm 1 [] [] (ofContMDiffMap _ hc) / ‖c‖, forall_mem_range.2 fun g ↦ ?_⟩
    rw [le_div_iff₀ (norm_pos_iff.2 h0)]
    have h := le_seminorm 1 [] [] (ofContMDiffMap _ hc) g
    rw [pow_one, invariantDeriv_nil_nil, coe_ofContMDiffMap] at h
    exact h
  · rintro rfl
    exact (schwartzSubmodule I H).zero_mem

end LieSchwartzFunction

end TauCeti
