/-
Copyright (c) 2026 Fedor K. Popov, Leonardo Rastelli, and Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, Leonardo Rastelli, Jin-Cheng Guu
-/
module

public import TauCeti.Algebra.DirectSum.Internal
public import Mathlib.Basic.Complex.Basic
public import TauCeti.Algebra.Vertex.Module.Ordinary.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Algebra.Ring.GeomSum

/-! # Weightwise restricted duality

The restricted dual of a split module consists of finite sums of functionals on
the individual weights. Evaluation uses the internal decomposition of the input.
The carrier and ordinary weight inclusions follow Popov and Rastelli's Lean
companion book (with Claude), §12.7, Definition 12.29 and Theorem 12.30.
The generalized weight and bidual comparisons follow the maintained Lean_VOA
files `McRaeM2Graded`, `McRaeM2Dual`, `McRaeM2DoubleDual` and
`LogTensorPzDoubleDual` (commit 72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1).
Tau Ceti integration by Jin-Cheng Guu, aided by Muse Spark and Codex.
-/

public section

noncomputable section

open scoped DirectSum BigOperators

namespace TauCeti.FormalVertexAxioms.WeakModule.RestrictedDual

variable {K M N P : Type*} [Field K] [DecidableEq K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [AddCommGroup P] [Module K P]

/-- The direct sum of the algebraic duals of the weight pieces. -/
abbrev Carrier (W : K → Submodule K M) := ⨁ a, Module.Dual K (W a)

variable (W : K → Submodule K M) (hW : DirectSum.IsInternal W)

/-- Additive group structure inherited by the restricted dual from the direct sum. -/
instance instAddCommGroupCarrier : AddCommGroup (Carrier W) :=
  DirectSum.instAddCommGroup

/-- Write a vector as its finitely supported family of weight components. -/
abbrev split : M ≃ₗ[K] ⨁ a, W a :=
  (LinearEquiv.ofBijective (DirectSum.coeLinearMap W) hW).symm

/-- The inclusion of the dual of one weight into the restricted dual. -/
abbrev incl (a : K) : Module.Dual K (W a) →ₗ[K] Carrier W :=
  DirectSum.lof K K (fun b ↦ Module.Dual K (W b)) a

/-- The subspace concentrated at one weight in the restricted dual. -/
abbrev weight (a : K) : Submodule K (Carrier W) :=
  DirectSum.summand K (fun b ↦ Module.Dual K (W b)) a

/-- Pair a supported functional with a vector, by projecting onto the functional's weights. -/
def pairing : Carrier W →ₗ[K] Module.Dual K M :=
  DirectSum.toModule K K (Module.Dual K M) fun a ↦
    ((DirectSum.component K K (fun b ↦ W b) a).comp (split W hW).toLinearMap).dualMap

@[simp]
theorem pairing_incl (a : K) (f : Module.Dual K (W a)) (x : M) :
    pairing W hW (incl W a f) x = f (split W hW x a) := by
  unfold pairing
  rw [DirectSum.toModule_lof]
  rfl

@[simp]
theorem pairing_subtype (f : Carrier W) (a : K) (x : W a) :
    pairing W hW f (x : M) = f a x := by
  let eval := Module.Dual.eval K M (x : M)
  let proj := DirectSum.component K K (fun b ↦ Module.Dual K (W b)) a
  have heq : eval.comp (pairing W hW) = (Module.Dual.eval K (W a) x).comp proj := by
    apply DirectSum.linearMap_ext K
    intro b
    apply LinearMap.ext
    intro g
    change pairing W hW (incl W b g) (x : M) = (incl W b g) a x
    rw [pairing_incl, hW.ofBijective_coeLinearMap_symm_eq_lof x.property]
    by_cases h : a = b
    · subst b
      simp [DirectSum.lof_eq_of]
    · simp [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne, h, Ne.symm h]
  exact DFunLike.congr_fun heq f

/-- The pairing separates restricted functionals. -/
theorem pairing_injective : Function.Injective (pairing W hW) := by
  intro f g h
  apply DFinsupp.ext
  intro a
  ext x
  simpa using DFunLike.congr_fun h (x : M)

/-- The pairing separates vectors. -/
theorem eq_zero_of_pairing_eq_zero (x : M) (h : ∀ f, pairing W hW f x = 0) : x = 0 := by
  apply (split W hW).injective
  rw [map_zero]
  apply DFinsupp.ext
  intro a
  apply (Module.forall_dual_apply_eq_zero_iff K (split W hW x a)).mp
  intro f
  simpa using h (incl W a f)

/-- A functional in the algebraic dual has finite weight support exactly when
its nonzero restrictions to weight spaces form a finite set. -/
theorem mem_range_pairing_iff (f : Module.Dual K M) :
    f ∈ (pairing W hW).range ↔ {a | f.comp (W a).subtype ≠ 0}.Finite := by
  classical
  have hcomponent (g : Carrier W) (a : K) :
      (pairing W hW g).comp (W a).subtype = g a :=
    LinearMap.ext fun x ↦ pairing_subtype W hW g a x
  constructor
  · rintro ⟨g, rfl⟩
    exact (g.support.finite_toSet).subset fun a ha ↦
      DFinsupp.mem_support_iff.mpr (by simpa only [Set.mem_ofPred_eq, hcomponent] using ha)
  · intro hf
    let g : Carrier W := DFinsupp.mk hf.toFinset fun a ↦ f.comp (W a).subtype
    refine ⟨g, ?_⟩
    apply (split W hW).symm.dualMap.injective
    apply DirectSum.linearMap_ext K
    intro a
    apply LinearMap.ext
    intro x
    have hs : (split W hW).symm (DirectSum.lof K K (fun b ↦ W b) a x) = (x : M) :=
      DirectSum.coeLinearMap_lof W a x
    change pairing W hW g ((split W hW).symm _) = f ((split W hW).symm _)
    rw [hs, pairing_subtype]
    change g a x = (f.comp (W a).subtype) x
    by_cases ha : a ∈ hf.toFinset
    · rw [show g a = f.comp (W a).subtype from DFinsupp.mk_of_mem ha]
    · rw [show g a = 0 from DFinsupp.mk_of_notMem ha,
        not_ne_iff.mp (mt hf.mem_toFinset.mpr ha)]

/-- The dual of a weight identifies with the corresponding inclusion image. -/
def weightEquiv (a : K) : Module.Dual K (W a) ≃ₗ[K] weight W a :=
  (LinearEquiv.ofInjective (incl W a) (DirectSum.of_injective a)).trans
    (LinearEquiv.ofEq _ _ (DirectSum.summand_def K (fun b ↦ Module.Dual K (W b)) a).symm)

theorem finrank_weight (a : K) [FiniteDimensional K (W a)] :
    Module.finrank K (weight W a) = Module.finrank K (W a) := by
  rw [← (weightEquiv W a).finrank_eq, Subspace.dual_finrank_eq]

theorem weight_eq_bot_iff (a : K) : weight W a = ⊥ ↔ W a = ⊥ := by
  constructor
  · intro hw
    refine le_antisymm (fun x hx ↦ (Submodule.mem_bot K).2 ?_) bot_le
    suffices h : (⟨x, hx⟩ : W a) = 0 from congrArg Subtype.val h
    apply (Module.forall_dual_apply_eq_zero_iff K _).mp
    intro f
    have hm : incl W a f ∈ weight W a :=
      DirectSum.lof_mem_summand (R := K) (M := fun b ↦ Module.Dual K (W b)) a f
    rw [hw, Submodule.mem_bot] at hm
    have hf : f = 0 := DirectSum.of_injective a (hm.trans ((incl W a).map_zero).symm)
    simp [hf]
  · intro hw
    refine le_antisymm (fun x hx ↦ (Submodule.mem_bot K).2 ?_) bot_le
    obtain ⟨f, rfl⟩ := DirectSum.mem_summand.mp hx
    have hf : f = 0 := by
      ext x
      have hx : (x : M) = 0 :=
        (Submodule.mem_bot K).mp (hw ▸ x.property)
      rw [show x = 0 from Subtype.ext hx]
      simp
    simp [hf]

@[simp]
theorem weightEquiv_apply_coe (a : K) (g : Module.Dual K (W a)) :
    (weightEquiv W a g : Carrier W) = incl W a g := by
  unfold weightEquiv
  rfl

/-- Evaluation identifies the original weight with the dual of the actual dual weight. -/
def evalWeightEquiv (a : K) [FiniteDimensional K (W a)] :
    W a ≃ₗ[K] Module.Dual K (weight W a) :=
  (Module.evalEquiv K (W a)).trans (weightEquiv W a).symm.dualMap

@[simp]
theorem evalWeightEquiv_apply (a : K) [FiniteDimensional K (W a)] (x : W a) (g : weight W a) :
    evalWeightEquiv W a x g = ((weightEquiv W a).symm g) x := by
  unfold evalWeightEquiv
  rfl

/-- The finite-dimensional evaluation equivalences assembled on the two sums. -/
def doubleDualEquiv (finite : ∀ a, FiniteDimensional K (W a)) :
    M ≃ₗ[K] Carrier (weight W) :=
  (split W hW).trans (DirectSum.congrLinearEquiv fun a ↦
    letI := finite a
    evalWeightEquiv W a)

@[simp]
theorem doubleDualEquiv_apply_component (finite : ∀ a, FiniteDimensional K (W a))
    (x : M) (a : K) (g : weight W a) :
    doubleDualEquiv W hW finite x a g = ((weightEquiv W a).symm g) (split W hW x a) := by
  unfold doubleDualEquiv
  rw [LinearEquiv.trans_apply, DirectSum.coe_congrLinearEquiv, DirectSum.lmap_apply]
  exact evalWeightEquiv_apply W a _ g

/-- The inverse applies the inverse of finite-dimensional evaluation on each weight. -/
theorem doubleDualEquiv_symm_split (finite : ∀ a, FiniteDimensional K (W a))
    (f : Carrier (weight W)) (a : K) :
    split W hW ((doubleDualEquiv W hW finite).symm f) a =
      (letI := finite a; (evalWeightEquiv W a).symm) (f a) := by
  let e := fun a ↦ (letI := finite a; evalWeightEquiv W a)
  have he : split W hW ((doubleDualEquiv W hW finite).symm f) =
      DirectSum.congrLinearEquiv (fun a ↦ (e a).symm) f := by
    unfold doubleDualEquiv
    rw [LinearEquiv.symm_trans_apply, LinearEquiv.apply_symm_apply]
    rfl
  rw [he, DirectSum.coe_congrLinearEquiv, DirectSum.lmap_apply]
  rfl

/-- Evaluation against any finitely supported functional, using the actual dual weights. -/
theorem pairing_doubleDualEquiv (finite : ∀ a, FiniteDimensional K (W a)) (x : M)
    (g : Carrier W) :
    pairing (weight W) DirectSum.isInternal_summand (doubleDualEquiv W hW finite x) g =
      pairing W hW g x := by
  let f := pairing (weight W) DirectSum.isInternal_summand (doubleDualEquiv W hW finite x)
  let e := (Module.Dual.eval K M x).comp (pairing W hW)
  have he : f = e := by
    apply DirectSum.linearMap_ext K
    intro a
    apply LinearMap.ext
    intro y
    change f (incl W a y) = pairing W hW (incl W a y) x
    unfold f
    rw [← weightEquiv_apply_coe, pairing_subtype, doubleDualEquiv_apply_component,
      LinearEquiv.symm_apply_apply, weightEquiv_apply_coe, pairing_incl]
  exact DFunLike.congr_fun he g

/-- The transpose of a linear map already restricted to each of the weight pieces. -/
def transpose (Z : K → Submodule K N) (f : ∀ a, W a →ₗ[K] Z a) :
    Carrier Z →ₗ[K] Carrier W :=
  DirectSum.lmap fun a ↦ (f a).dualMap

omit [DecidableEq K] in
@[simp]
theorem transpose_component (Z : K → Submodule K N) (f : ∀ a, W a →ₗ[K] Z a)
    (g : Carrier Z) (a : K) (x : W a) :
    transpose W Z f g a x = g a (f a x) := by
  unfold transpose
  rfl

omit [DecidableEq K] in
@[simp]
theorem transpose_id : transpose W W (fun _ ↦ LinearMap.id) = LinearMap.id := by
  ext g a x
  rfl

omit [DecidableEq K] in
theorem transpose_comp (Z : K → Submodule K N) (Y : K → Submodule K P)
    (f : ∀ a, W a →ₗ[K] Z a) (g : ∀ a, Z a →ₗ[K] Y a) :
    transpose W Y (fun a ↦ (g a).comp (f a)) =
      (transpose W Z f).comp (transpose Z Y g) := by
  ext h a x
  rfl

/-- The transpose is adjoint to the given map on arbitrary vectors. -/
theorem pairing_transpose (Z : K → Submodule K N) (hZ : DirectSum.IsInternal Z)
    (f : M →ₗ[K] N) (mapsWeight : ∀ a, Set.MapsTo f (W a) (Z a)) (g : Carrier Z) :
    pairing W hW (transpose W Z (fun a ↦ f.restrict (mapsWeight a)) g) =
      (pairing Z hZ g).comp f := by
  apply (split W hW).symm.dualMap.injective
  apply DirectSum.linearMap_ext K
  intro a
  apply LinearMap.ext
  intro x
  have hs : (split W hW).symm (DirectSum.lof K K (fun b ↦ W b) a x) = (x : M) :=
    DirectSum.coeLinearMap_lof W a x
  change pairing W hW (transpose W Z _ g) ((split W hW).symm _) =
    pairing Z hZ g (f ((split W hW).symm _))
  rw [hs, pairing_subtype, transpose_component, ← pairing_subtype Z hZ]
  rfl

/-- Transposition sends a single dual weight into the corresponding dual weight. -/
theorem mapsTo_transpose_weight (Z : K → Submodule K N) (f : ∀ a, W a →ₗ[K] Z a) (a : K) :
    Set.MapsTo (transpose W Z f) (weight Z a) (weight W a) := by
  intro φ hφ
  obtain ⟨g, rfl⟩ := DirectSum.mem_summand.mp hφ
  unfold transpose
  rw [DirectSum.lmap_of]
  exact DirectSum.of_mem_summand a _

/-- The transpose applied twice, using the actual dual weights for the second step. -/
def doubleTranspose (Z : K → Submodule K N) (f : ∀ a, W a →ₗ[K] Z a) :
    Carrier (weight W) →ₗ[K] Carrier (weight Z) :=
  transpose (weight Z) (weight W) (fun a ↦
    (transpose W Z f).restrict (mapsTo_transpose_weight W Z f a))

/-- Evaluation commutes with the double transpose of every weight-preserving map. -/
theorem doubleDualEquiv_natural (Z : K → Submodule K N) (hZ : DirectSum.IsInternal Z)
    (finiteW : ∀ a, FiniteDimensional K (W a)) (finiteZ : ∀ a, FiniteDimensional K (Z a))
    (f : M →ₗ[K] N) (mapsWeight : ∀ a, Set.MapsTo f (W a) (Z a)) (x : M) :
    doubleTranspose W Z (fun a ↦ f.restrict (mapsWeight a)) (doubleDualEquiv W hW finiteW x) =
      doubleDualEquiv Z hZ finiteZ (f x) := by
  let fW := fun a ↦ f.restrict (mapsWeight a)
  apply pairing_injective (weight Z) DirectSum.isInternal_summand
  apply LinearMap.ext
  intro g
  have hfirst := DFunLike.congr_fun (pairing_transpose W hW Z hZ f mapsWeight g) x
  have hsecond := DFunLike.congr_fun
    (pairing_transpose (weight Z) DirectSum.isInternal_summand
      (weight W) DirectSum.isInternal_summand (transpose W Z fW)
      (mapsTo_transpose_weight W Z fW) (doubleDualEquiv W hW finiteW x)) g
  change pairing (weight Z) DirectSum.isInternal_summand
      (doubleTranspose W Z fW (doubleDualEquiv W hW finiteW x)) g =
    pairing (weight Z) DirectSum.isInternal_summand (doubleDualEquiv Z hZ finiteZ (f x)) g
  unfold doubleTranspose
  rw [hsecond, LinearMap.comp_apply, pairing_doubleDualEquiv, pairing_doubleDualEquiv]
  exact hfirst

section Spectral

variable (T : Module.End K M) (stable : ∀ a, Set.MapsTo T (W a) (W a))

/-- The restriction of the initial operator to one weight. -/
def weightOp (a : K) : Module.End K (W a) := T.restrict (stable a)

/-- The operator induced by precomposition on the restricted dual. -/
def dualOp : Module.End K (Carrier W) := transpose W W (weightOp W T stable)

theorem pairing_dualOp (f : Carrier W) :
    pairing W hW (dualOp W T stable f) = (pairing W hW f).comp T :=
  pairing_transpose W hW W hW T stable f

omit [DecidableEq K] in
theorem weightOp_sub_pow (a b : K) (n : ℕ) (x : W b) :
    (((weightOp W T stable b - a • 1) ^ n) x : M) = ((T - a • 1) ^ n) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
    change T (↑(((weightOp W T stable b - a • 1) ^ n) x)) -
        a • (↑(((weightOp W T stable b - a • 1) ^ n) x) : M) =
      T (((T - a • 1) ^ n) x) - a • (((T - a • 1) ^ n) x)
    rw [ih]

omit [DecidableEq K] in
theorem dualOp_sub_pow_component (a b : K) (n : ℕ) (f : Carrier W) (x : W b) :
    ((dualOp W T stable - a • (1 : Module.End K (Carrier W))) ^ n) f b x =
      f b (((weightOp W T stable b - a • 1) ^ n) x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ, mul_apply_eq_comp]
    let g := ((dualOp W T stable - a • (1 : Module.End K (Carrier W))) ^ n) f
    change dualOp W T stable g b x - a • (g b x) = _
    rw [show dualOp W T stable g b x = g b (weightOp W T stable b x) from
      transpose_component W W _ _ _ _]
    dsimp only [g]
    rw [ih, ih, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
      map_sub, map_smul, map_sub, map_smul]

omit [DecidableEq K] in
/-- Each actual finite generalized weight has nilpotence exponent at most its dimension. -/
theorem weightOp_sub_pow_finrank (a : K) [FiniteDimensional K (W a)]
    (hWgen : W a ≤ T.maxGenEigenspace a) :
    (weightOp W T stable a - a • 1) ^ Module.finrank K (W a) = 0 := by
  apply LinearMap.ext
  intro x
  have hx : x ∈ (weightOp W T stable a).maxGenEigenspace a := by
    obtain ⟨n, hn⟩ := (Module.End.mem_maxGenEigenspace T a x).mp (hWgen x.property)
    exact (Module.End.mem_maxGenEigenspace _ _ _).mpr
      ⟨n, Subtype.ext ((weightOp_sub_pow W T stable a a n x).trans hn)⟩
  rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank,
    Module.End.mem_genEigenspace_nat, LinearMap.mem_ker] at hx
  simpa only [LinearMap.zero_apply] using hx

omit [DecidableEq K] in
private theorem isUnit_smul_one_add_of_pow_eq_zero {X : Type*}
    [AddCommGroup X] [Module K X] (N : Module.End K X) (d : K) (hd : d ≠ 0)
    {n : ℕ} (hn : N ^ n = 0) : IsUnit (d • 1 + N) := by
  let t : Module.End K X := (-d⁻¹) • N
  have ht : t ^ n = 0 := by rw [show t = (-d⁻¹) • N from rfl, smul_pow, hn, smul_zero]
  have hsum : (∑ j ∈ Finset.range n, t ^ j) * (1 - t) = 1 := by
    rw [geom_sum_mul_neg, ht, sub_zero]
  have hcomm : Commute t (∑ j ∈ Finset.range n, t ^ j) :=
    Commute.sum_right _ _ t fun j _ ↦ (Commute.refl t).pow_right j
  have hunit : IsUnit (1 - t) :=
    ⟨⟨1 - t, ∑ j ∈ Finset.range n, t ^ j,
      ((Commute.one_left _).sub_left hcomm).eq.trans hsum, hsum⟩, rfl⟩
  have hdunit : IsUnit (algebraMap K (Module.End K X) d) :=
    (isUnit_iff_ne_zero.mpr hd).map _
  have heq : d • (1 - t) = (d • 1 + N : Module.End K X) := by
    simp [t, smul_smul, hd, sub_eq_add_neg]
  rw [← heq, Algebra.smul_def]
  exact hdunit.mul hunit

/-- A restricted functional belongs to weight `a` exactly when its other components vanish. -/
theorem mem_weight_iff (a : K) (f : Carrier W) :
    f ∈ weight W a ↔ ∀ b, b ≠ a → f b = 0 := by
  rw [DirectSum.mem_summand]
  constructor
  · rintro ⟨g, rfl⟩ b hb
    exact DirectSum.of_eq_of_ne (β := fun c ↦ Module.Dual K (W c)) a b g hb
  · intro h
    refine ⟨f a, DFinsupp.ext fun b ↦ ?_⟩
    by_cases hb : b = a
    · subst b
      exact DirectSum.of_eq_same (β := fun c ↦ Module.Dual K (W c)) a (f a)
    · exact (DirectSum.of_eq_of_ne (β := fun c ↦ Module.Dual K (W c)) a b (f a) hb).trans
        (h b hb).symm

omit [DecidableEq K] in
private theorem component_eq_zero_of_dualOp_sub_pow_eq_zero
    (a b : K) (hab : b ≠ a) (f : Carrier W) {k n : ℕ}
    (hn : (weightOp W T stable b - b • 1) ^ n = 0)
    (hf : ((dualOp W T stable - a • (1 : Module.End K (Carrier W))) ^ k) f = 0) :
    f b = 0 := by
  have hunit : IsUnit (weightOp W T stable b - a • 1) := by
    have heq : weightOp W T stable b - a • 1 =
        (b - a) • 1 + (weightOp W T stable b - b • 1) := by
      rw [sub_smul (b : K) a (1 : Module.End K (W b))]
      abel
    rw [heq]
    exact isUnit_smul_one_add_of_pow_eq_zero _ _ (sub_ne_zero.mpr hab) hn
  obtain ⟨u, hu⟩ := hunit.pow k
  apply LinearMap.ext
  intro x
  let y := (↑u⁻¹ : Module.End K (W b)) x
  have hxy : ((weightOp W T stable b - a • 1) ^ k) y = x := by
    rw [← hu]
    exact DFunLike.congr_fun u.mul_inv x
  have ev := dualOp_sub_pow_component W T stable a b k f y
  rw [hf, hxy] at ev
  exact ev.symm

private theorem dualOp_sub_pow_eq_zero_of_mem_weight
    (a : K) (f : Carrier W) (hf : f ∈ weight W a) {n : ℕ}
    (hn : (weightOp W T stable a - a • 1) ^ n = 0) :
    ((dualOp W T stable - a • (1 : Module.End K (Carrier W))) ^ n) f = 0 := by
  apply DFinsupp.ext
  intro b
  apply LinearMap.ext
  intro x
  rw [dualOp_sub_pow_component]
  by_cases hb : b = a
  · subst b
    simp [hn]
  · rw [(mem_weight_iff W a f).mp hf b hb]
    rfl

/-- The nilpotent part of the dual operator vanishes at the dimension of that weight. -/
theorem dualOp_sub_pow_finrank (a : K) [FiniteDimensional K (W a)]
    (hWgen : W a ≤ T.maxGenEigenspace a) (f : Carrier W) (hf : f ∈ weight W a) :
    ((dualOp W T stable - a • (1 : Module.End K (Carrier W))) ^
      Module.finrank K (W a)) f = 0 :=
  dualOp_sub_pow_eq_zero_of_mem_weight W T stable a f hf
    (weightOp_sub_pow_finrank W T stable a hWgen)

/-- Each maximal generalized eigenspace is precisely one direct summand of the dual. -/
theorem maxGenEigenspace_dualOp (a : K)
    (hn : ∀ b, ∃ n : ℕ, (weightOp W T stable b - b • 1) ^ n = 0) :
    (dualOp W T stable).maxGenEigenspace a = weight W a := by
  ext f
  rw [Module.End.mem_maxGenEigenspace]
  constructor
  · rintro ⟨k, hk⟩
    rw [mem_weight_iff]
    intro b hb
    obtain ⟨n, h⟩ := hn b
    exact component_eq_zero_of_dualOp_sub_pow_eq_zero W T stable a b hb f h hk
  · intro hf
    obtain ⟨n, h⟩ := hn a
    exact ⟨n, dualOp_sub_pow_eq_zero_of_mem_weight W T stable a f hf h⟩

/-- For a split ordinary module the actual eigenspaces are its dual weight pieces. -/
theorem eigenspace_dualOp (a : K)
    (hscalar : ∀ b, weightOp W T stable b = b • 1) :
    (dualOp W T stable).eigenspace a = weight W a := by
  have hn (b : K) : (weightOp W T stable b - b • 1) ^ (1 : ℕ) = 0 := by
    simp [hscalar]
  ext f
  rw [Module.End.mem_eigenspace_iff, ← sub_eq_zero]
  change (dualOp W T stable - a • (1 : Module.End K (Carrier W))) f = 0 ↔ _
  rw [← pow_one (dualOp W T stable - a • (1 : Module.End K (Carrier W)))]
  constructor
  · intro hf
    rw [mem_weight_iff]
    exact fun b hb ↦ component_eq_zero_of_dualOp_sub_pow_eq_zero W T stable a b hb f (hn b) hf
  · intro hf
    exact dualOp_sub_pow_eq_zero_of_mem_weight W T stable a f hf (hn a)

theorem mapsTo_dualOp_weight (a : K) :
    Set.MapsTo (dualOp W T stable) (weight W a) (weight W a) := by
  unfold dualOp
  exact mapsTo_transpose_weight W W (weightOp W T stable) a

/-- The double-dual evaluation equivalence intertwines the weight operator. -/
theorem doubleDualEquiv_dualOp (finite : ∀ a, FiniteDimensional K (W a)) (x : M) :
    dualOp (weight W) (dualOp W T stable)
        (mapsTo_dualOp_weight W T stable) (doubleDualEquiv W hW finite x) =
      doubleDualEquiv W hW finite (T x) := by
  rw [show dualOp (weight W) (dualOp W T stable) (mapsTo_dualOp_weight W T stable) =
      doubleTranspose W W (weightOp W T stable) from by
    unfold dualOp doubleTranspose weightOp
    rfl]
  exact doubleDualEquiv_natural W hW W hW finite finite T stable x

end Spectral

/-- The two choices of spectral pieces in the restricted-dual construction. -/
inductive WeightKind where
  | ordinary
  | generalized

variable {V Q : Type*} [CharZero K] [AddCommGroup V] [Module K V]
  [AddCommGroup Q] [Module K Q] {A : VertexOperatorAlgebraAxioms K V}

/-- The actual ordinary or maximal generalized spectral pieces of an endomorphism. -/
def WeightKind.piece (kind : WeightKind) (L : Module.End K M) (a : K) : Submodule K M :=
  match kind with
  | .ordinary => L.eigenspace a
  | .generalized => L.maxGenEigenspace a

omit [DecidableEq K] [CharZero K] in
theorem WeightKind.mapsTo_piece (kind : WeightKind) {S : Module.End K M} {T : Module.End K N}
    (f : M →ₗ[K] N) (h : T.comp f = f.comp S) (a : K) :
    Set.MapsTo f (kind.piece S a) (kind.piece T a) := by
  cases kind with
  | ordinary => exact Module.End.mapsTo_genEigenspace_of_comp f h a 1
  | generalized => exact Module.End.mapsTo_genEigenspace_of_comp f h a ⊤

variable (kind : WeightKind) (B : A.WeakModule M) (C : A.WeakModule N) {D : A.WeakModule Q}

/-- The spectral pieces of the native conformal zero mode. -/
abbrev nativeWeights : K → Submodule K M := kind.piece (B.L 0)

omit [DecidableEq K] in
theorem ordinary_nativeWeights : nativeWeights .ordinary B = B.weightSpace := by
  funext a
  unfold nativeWeights WeightKind.piece
  exact (B.weightSpace_def a).symm

/-- The existing ordinary-module condition supplies the required internal decomposition. -/
theorem ordinary_nativeWeights_isInternal (h : B.IsOrdinary) :
    DirectSum.IsInternal (nativeWeights .ordinary B) := by
  rw [ordinary_nativeWeights]
  exact h.isInternal

/-- The weightwise restricted dual of a native weak module. -/
abbrev NativeDual := Carrier (nativeWeights kind B)

omit [DecidableEq K] in
theorem L_zero_mapsTo_nativeWeights (a : K) :
    Set.MapsTo (B.L 0) (nativeWeights kind B a) (nativeWeights kind B a) :=
  kind.mapsTo_piece (B.L 0) rfl a

/-- The restricted zero mode, given by precomposition with the native zero mode. -/
def nativeDualL : Module.End K (NativeDual kind B) :=
  dualOp (nativeWeights kind B) (B.L 0) (L_zero_mapsTo_nativeWeights kind B)

theorem nativeDualL_pairing (hB : DirectSum.IsInternal (nativeWeights kind B))
    (g : NativeDual kind B) :
    pairing (nativeWeights kind B) hB (nativeDualL kind B g) =
      (pairing (nativeWeights kind B) hB g).comp (B.L 0) := by
  unfold nativeDualL
  exact pairing_dualOp _ hB _ _ g

theorem nativeDualL_piece (finite : ∀ a, FiniteDimensional K (nativeWeights kind B a)) (a : K) :
    kind.piece (nativeDualL kind B) a = weight (nativeWeights kind B) a := by
  unfold nativeDualL
  cases kind with
  | ordinary =>
    unfold WeightKind.piece
    apply eigenspace_dualOp
    intro b
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact Module.End.mem_eigenspace_iff.mp x.property
  | generalized =>
    unfold WeightKind.piece
    apply maxGenEigenspace_dualOp
    intro b
    let := finite b
    exact ⟨_, weightOp_sub_pow_finrank _ _ _ b le_rfl⟩

/-- The actual spectral pieces of the dual form an internal direct sum. -/
theorem nativeDualL_isInternal (finite : ∀ a, FiniteDimensional K (nativeWeights kind B a)) :
    DirectSum.IsInternal (kind.piece (nativeDualL kind B)) := by
  rw [show kind.piece (nativeDualL kind B) = weight (nativeWeights kind B) from
    funext (nativeDualL_piece kind B finite)]
  exact DirectSum.isInternal_summand

omit [DecidableEq K] in
theorem nativeDualL_finiteDimensional
    (finite : ∀ a, FiniteDimensional K (nativeWeights kind B a)) (a : K) :
    FiniteDimensional K (kind.piece (nativeDualL kind B) a) := by
  classical
  rw [nativeDualL_piece kind B finite]
  let := finite a
  exact FiniteDimensional.of_surjective (weightEquiv (nativeWeights kind B) a).toLinearMap
    (weightEquiv (nativeWeights kind B) a).surjective

omit [DecidableEq K] in
theorem nativeDualL_finrank (finite : ∀ a, FiniteDimensional K (nativeWeights kind B a)) (a : K) :
    Module.finrank K (kind.piece (nativeDualL kind B) a) =
      Module.finrank K (nativeWeights kind B a) := by
  classical
  rw [nativeDualL_piece kind B finite]
  let := finite a
  exact finrank_weight _ a

omit [DecidableEq K] in
theorem nativeDualL_piece_eq_bot_iff
    (finite : ∀ a, FiniteDimensional K (nativeWeights kind B a)) (a : K) :
    kind.piece (nativeDualL kind B) a = ⊥ ↔ nativeWeights kind B a = ⊥ := by
  classical
  rw [nativeDualL_piece kind B finite, weight_eq_bot_iff]

omit [DecidableEq K] in
/-- An integer cutoff for a given weight coset is preserved in both directions. -/
theorem nativeDualL_lowerCoset (finite : ∀ a, FiniteDimensional K (nativeWeights kind B a))
    (a : K) (n₀ : ℤ) :
    (∀ n : ℤ, n < n₀ → kind.piece (nativeDualL kind B) (a + n) = ⊥) ↔
    (∀ n : ℤ, n < n₀ → nativeWeights kind B (a + n) = ⊥) := by
  classical
  simp only [nativeDualL_piece_eq_bot_iff kind B finite]

/-- A given global lower bound on the real parts of weights is preserved in both directions. -/
theorem nativeDualL_lowerReal [Module ℂ V] [Module ℂ M]
    {Aℂ : VertexOperatorAlgebraAxioms ℂ V} (Bℂ : Aℂ.WeakModule M)
    (finite : ∀ a, FiniteDimensional ℂ (nativeWeights kind Bℂ a)) (bound : ℝ) :
    (∀ a : ℂ, a.re < bound → kind.piece (nativeDualL kind Bℂ) a = ⊥) ↔
    (∀ a : ℂ, a.re < bound → nativeWeights kind Bℂ a = ⊥) := by
  simp only [nativeDualL_piece_eq_bot_iff kind Bℂ finite]

omit [DecidableEq K] in
theorem mapsTo_nativeWeights (f : Hom B C) (a : K) :
    Set.MapsTo f.toLinearMap (nativeWeights kind B a) (nativeWeights kind C a) :=
  kind.mapsTo_piece f.toLinearMap (LinearMap.ext fun x ↦ (f.map_L_apply 0 x).symm) a

/-- The restricted transpose of a native all-mode module homomorphism. -/
def nativeTranspose (f : Hom B C) : NativeDual kind C →ₗ[K] NativeDual kind B :=
  transpose (nativeWeights kind B) (nativeWeights kind C)
    (fun a ↦ f.toLinearMap.restrict (mapsTo_nativeWeights kind B C f a))

omit [DecidableEq K] in
@[simp]
theorem nativeTranspose_id : nativeTranspose kind B B (Hom.id B) = LinearMap.id := by
  unfold nativeTranspose
  rw [← transpose_id (nativeWeights kind B)]
  congr 1
  funext a
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  simp only [LinearMap.restrict_apply, Hom.toLinearMap_id, LinearMap.id_apply]

omit [DecidableEq K] in
theorem nativeTranspose_comp (f : Hom B C) (g : Hom C D) :
    nativeTranspose kind B D (g.comp f) =
      (nativeTranspose kind B C f).comp (nativeTranspose kind C D g) := by
  unfold nativeTranspose
  rw [← transpose_comp]
  congr 1
  funext a
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (g.comp f).toLinearMap (x : M) = g.toLinearMap (f.toLinearMap (x : M))
  rw [Hom.toLinearMap_comp, LinearMap.comp_apply]

theorem nativeTranspose_pairing (hB : DirectSum.IsInternal (nativeWeights kind B))
    (hC : DirectSum.IsInternal (nativeWeights kind C)) (f : Hom B C) (g : NativeDual kind C) :
    pairing (nativeWeights kind B) hB (nativeTranspose kind B C f g) =
      (pairing (nativeWeights kind C) hC g).comp f.toLinearMap := by
  unfold nativeTranspose
  exact pairing_transpose _ hB _ hC _ _ g

theorem nativeTranspose_nativeDualL (hB : DirectSum.IsInternal (nativeWeights kind B))
    (hC : DirectSum.IsInternal (nativeWeights kind C)) (f : Hom B C) (g : NativeDual kind C) :
    nativeTranspose kind B C f (nativeDualL kind C g) =
      nativeDualL kind B (nativeTranspose kind B C f g) := by
  apply pairing_injective _ hB
  apply LinearMap.ext
  intro x
  rw [nativeTranspose_pairing kind B C hB hC, nativeDualL_pairing kind C hC,
    LinearMap.comp_apply, LinearMap.comp_apply, nativeDualL_pairing kind B hB,
    LinearMap.comp_apply, nativeTranspose_pairing kind B C hB hC, LinearMap.comp_apply]
  exact congrArg (pairing (nativeWeights kind C) hC g) (f.map_L_apply 0 x).symm

/-- The double transpose of a native all-mode map between the restricted double duals. -/
def nativeDoubleTranspose (f : Hom B C) :
    Carrier (weight (nativeWeights kind B)) →ₗ[K] Carrier (weight (nativeWeights kind C)) :=
  doubleTranspose (nativeWeights kind B) (nativeWeights kind C)
    (fun a ↦ f.toLinearMap.restrict (mapsTo_nativeWeights kind B C f a))

theorem nativeDoubleTranspose_eval (hB : DirectSum.IsInternal (nativeWeights kind B))
    (hC : DirectSum.IsInternal (nativeWeights kind C))
    (finiteB : ∀ a, FiniteDimensional K (nativeWeights kind B a))
    (finiteC : ∀ a, FiniteDimensional K (nativeWeights kind C a)) (f : Hom B C) (x : M) :
    nativeDoubleTranspose kind B C f (doubleDualEquiv (nativeWeights kind B) hB finiteB x) =
      doubleDualEquiv (nativeWeights kind C) hC finiteC (f x) := by
  unfold nativeDoubleTranspose
  exact doubleDualEquiv_natural _ hB _ hC finiteB finiteC f.toLinearMap _ x

end TauCeti.FormalVertexAxioms.WeakModule.RestrictedDual
