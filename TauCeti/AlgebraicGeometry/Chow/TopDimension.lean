/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import TauCeti.AlgebraicGeometry.Chow.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
public import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.Topology.KrullDimension.Basic
import TauCeti.Topology.KrullDimension.Irreducible

/-!
# Cycles on quasi-compact schemes and the Chow group in the top dimension

On a quasi-compact scheme `X` a cycle, having locally finite support, has finite support. Hence the
group `Z_k(X)` of `k`-cycles is the free abelian group on the points of dimension `k`, the generic
points of the integral closed subschemes of dimension `k`:

* `Chow.cyclesOfDimensionEquivFinsupp X k`: the identification of `Z_k(X)` with the finitely
  supported functions on the points of dimension `k`, reading off the coefficients;
* `Chow.cyclesOfDimensionBasis X k`: the basis of `Z_k(X)` given by the cycles `[x]` of the points
  `x` of dimension `k`;
* `Chow.mem_of_forall_single_mem`: a subgroup of `Z_k(X)` containing `[x]` for every point `x` of
  the support of a cycle contains the cycle.

On an irreducible scheme of dimension `n` locally of finite type over a field, the point basis
also gives the rational extension of component classes in codimension `p`
(`Chow.componentClassLinear`). Its image is their span (`Chow.range_componentClassLinear`).

Now let `X` be a locally Noetherian scheme of dimension at most `n`. It has no integral closed
subschemes of dimension `n + 1`, so no nonzero `n`-cycle is rationally equivalent to zero and the
class map `Z_n(X) → CH_n(X)` is an isomorphism (`Chow.cycleClassEquiv`). Moreover a point of
dimension `n` has no proper generization, so the points of dimension `n` are exactly the generic
points of the irreducible components of dimension `n`
(`Chow.mem_pointsOfDimension_iff_of_topologicalKrullDim_le`,
`Chow.pointsOfDimensionEquivIrreducibleComponents`). Together:

* `Chow.ChowGroup.basisOfTopologicalKrullDimLE`: for `X` moreover quasi-compact, `CH_n(X)` is free
  with basis the fundamental classes `[closure {x}]` of the `n`-dimensional irreducible components;
* `Chow.ChowGroup.finrank_eq_ncard_of_topologicalKrullDim_le`: for `X` Noetherian there are
  finitely many of them (`Chow.finite_pointsOfDimension_of_topologicalKrullDim_le`), and the rank
  of `CH_n(X)` is their number.

## References

* W. Fulton, *Intersection Theory*, 2nd ed., Example 1.3.2.
* [The Stacks Project, Section 42.8](https://stacks.math.columbia.edu/tag/02QQ) for cycles.
-/

public section

open AlgebraicGeometry Order TopologicalSpace

universe u v

namespace TauCeti.AlgebraicGeometry.Chow

open AlgebraicGeometry.Scheme.IdealSheafData in
/-- The generic point of the reduced closure of a point of dimension `d` has dimension `d`. -/
theorem genericPoint_subscheme_vanishingIdeal_closure_mem_pointsOfDimension
    {X : Scheme.{u}} {d : ℤ} {x : X} (hx : x ∈ pointsOfDimension X d) :
    genericPoint (vanishingIdeal ⟨closure {x}, isClosed_closure⟩).subscheme ∈
      pointsOfDimension (vanishingIdeal ⟨closure {x}, isClosed_closure⟩).subscheme d := by
  rwa [mem_pointsOfDimension,
    ← (vanishingIdeal ⟨closure {x}, isClosed_closure⟩).subschemeι.height_apply_eq_height,
    subschemeι_genericPoint_vanishingIdeal_closure_singleton, ← mem_pointsOfDimension]

open AlgebraicGeometry.Scheme.IdealSheafData in
/-- The reduced closure of a point of dimension `d` is a closed subscheme of Krull
dimension `d`. -/
theorem topologicalKrullDim_subscheme_vanishingIdeal_closure_of_mem_pointsOfDimension
    {X : Scheme.{u}} {d : ℕ} {x : X} (hx : x ∈ pointsOfDimension X d) :
    topologicalKrullDim (vanishingIdeal ⟨closure {x}, isClosed_closure⟩).subscheme = d := by
  obtain ⟨n, hn, hn'⟩ := mem_pointsOfDimension.mp hx
  obtain rfl : n = d := by omega
  let I := vanishingIdeal (⟨closure {x}, isClosed_closure⟩ : Closeds X)
  have h := I.subschemeι.height_apply_eq_height (genericPoint I.subscheme)
  rw [subschemeι_genericPoint_vanishingIdeal_closure_singleton, hn] at h
  rw [← (genericPoint_spec I.subscheme).height_eq_topologicalKrullDim, ← h]
  norm_cast

/-! ### Cycles on a quasi-compact scheme -/

section Compact

variable (X : Scheme.{u}) [CompactSpace X] (k : ℤ)

/-- On a quasi-compact scheme, the `k`-cycles are the finitely supported functions on the points
of dimension `k`: a cycle corresponds to its coefficients. -/
noncomputable def cyclesOfDimensionEquivFinsupp :
    cyclesOfDimension X k ≃ₗ[ℤ] (pointsOfDimension X k →₀ ℤ) :=
  -- The body of `cyclesOfDimension` is not exposed, so it is identified by its membership lemma.
  have h : cyclesOfDimension X k =
      Function.locallyFinsuppWithin.supported ℤ Set.univ (pointsOfDimension X k) :=
    AddSubgroup.ext fun _ ↦
      mem_cyclesOfDimension_iff.trans Function.locallyFinsuppWithin.mem_supported.symm
  ((AddEquiv.addSubgroupCongr h).trans
    (Function.locallyFinsuppWithin.supportedEquivFinsupp ℤ _)).toIntLinearEquiv

/-- The coefficients of a cycle under `cyclesOfDimensionEquivFinsupp`. -/
@[simp]
lemma cyclesOfDimensionEquivFinsupp_apply (α : cyclesOfDimension X k)
    (x : pointsOfDimension X k) :
    cyclesOfDimensionEquivFinsupp X k α x = (α : AlgebraicCycle X ℤ) x := by
  rw [cyclesOfDimensionEquivFinsupp, AddEquiv.coe_toIntLinearEquiv, AddEquiv.trans_apply,
    Function.locallyFinsuppWithin.supportedEquivFinsupp_apply, AddEquiv.addSubgroupCongr_apply]

/-- The cycle with given coefficients, under `cyclesOfDimensionEquivFinsupp`, at a point of
dimension `k`. -/
@[simp]
lemma cyclesOfDimensionEquivFinsupp_symm_apply (f : pointsOfDimension X k →₀ ℤ)
    (x : pointsOfDimension X k) :
    ((cyclesOfDimensionEquivFinsupp X k).symm f : AlgebraicCycle X ℤ) x = f x := by
  rw [← cyclesOfDimensionEquivFinsupp_apply, LinearEquiv.apply_symm_apply]

/-- The basis of the `k`-cycles on a quasi-compact scheme given by the cycles `[x]` of the points
of dimension `k` (`coe_cyclesOfDimensionBasis`). -/
noncomputable def cyclesOfDimensionBasis :
    Module.Basis (pointsOfDimension X k) ℤ (cyclesOfDimension X k) :=
  .ofRepr (cyclesOfDimensionEquivFinsupp X k)

/-- The coordinates of a cycle in `cyclesOfDimensionBasis` are its coefficients. -/
@[simp]
lemma cyclesOfDimensionBasis_repr_apply (α : cyclesOfDimension X k) (x : pointsOfDimension X k) :
    (cyclesOfDimensionBasis X k).repr α x = (α : AlgebraicCycle X ℤ) x :=
  cyclesOfDimensionEquivFinsupp_apply X k α x

/-- The basis vector of `cyclesOfDimensionBasis` at a point `x` of dimension `k` is the cycle `[x]`
with coefficient one at `x`. -/
@[simp]
lemma coe_cyclesOfDimensionBasis [DecidableEq X] (x : pointsOfDimension X k) :
    (cyclesOfDimensionBasis X k x : AlgebraicCycle X ℤ) =
      Function.locallyFinsuppWithin.single x.val 1 := by
  ext y
  rw [Function.locallyFinsuppWithin.single_apply]
  by_cases hy : y ∈ pointsOfDimension X k
  · rw [← cyclesOfDimensionBasis_repr_apply X k _ ⟨y, hy⟩,
      DFunLike.congr_fun ((cyclesOfDimensionBasis X k).repr_self x) ⟨y, hy⟩, Finsupp.single_apply]
    simp only [← Subtype.coe_inj, eq_comm]
  · have hne : y ≠ x.val := fun h ↦ hy (h ▸ x.property)
    simp only [hne, ite_false]
    exact apply_eq_zero_of_notMem_pointsOfDimension (cyclesOfDimensionBasis X k x).property hy

variable {X k} in
/-- On a quasi-compact scheme, a subgroup of the `k`-cycles which contains the cycles `[x]` of the
points `x` of the support of `α` contains `α`. -/
lemma mem_of_forall_single_mem [DecidableEq X] (T : AddSubgroup (cyclesOfDimension X k))
    (α : cyclesOfDimension X k)
    (h : ∀ x (hx : x ∈ pointsOfDimension X k), (α : AlgebraicCycle X ℤ) x ≠ 0 →
      ⟨Function.locallyFinsuppWithin.single x 1, single_mem_cyclesOfDimension hx 1⟩ ∈ T) :
    α ∈ T := by
  rw [← (cyclesOfDimensionBasis X k).linearCombination_repr α, Finsupp.linearCombination_apply]
  refine sum_mem fun x hx ↦ zsmul_mem ?_ _
  rw [Finsupp.mem_support_iff, cyclesOfDimensionBasis_repr_apply] at hx
  convert h x.val x.property hx
  exact coe_cyclesOfDimensionBasis _ _ x

end Compact

/-! ### Rational classes of components

The singleton-span description follows HodgeConjecture,
Definitions/AlgebraicGeometry/Cycle/FundamentalClass.lean, by the Formal Conjectures authors.
-/

section ComponentClasses

open scoped TensorProduct

variable (κ : Type u) [Field κ] {X : Scheme.{u}} [X.Over (Spec (.of κ))]
  [LocallyOfFiniteType (X ↘ Spec (.of κ))] [IrreducibleSpace X]
  {n p : ℕ}

include κ

/-- On an irreducible scheme of dimension `n`, codimension `p` is equivalent to
closure dimension `n-p`. The subtraction is in `ℤ` so that the assertion also covers
`p > n`. -/
lemma mem_pointsOfDimension_sub_iff_coheight (hn : topologicalKrullDim X = n) (x : X) :
    x ∈ pointsOfDimension X ((n : ℤ) - p) ↔ coheight x = p := by
  obtain ⟨c, d, hc, hd, hcd⟩ := exists_coheight_height κ hn x
  constructor
  · intro hx
    obtain ⟨d', hd', hd'n⟩ := mem_pointsOfDimension.mp hx
    have hdd' : d = d' := by exact_mod_cast hd.symm.trans hd'
    have hcp : c = p := by omega
    simpa [hcp] using hc
  · intro hx
    have hcp : c = p := by exact_mod_cast hc.symm.trans hx
    refine mem_pointsOfDimension.mpr ⟨d, hd, ?_⟩
    omega

variable [CompactSpace X] {V : Type v} [AddCommGroup V]

/-- The integral cycle class with prescribed values on the codimension-`p` point basis. -/
noncomputable def componentClassIntegral (hn : topologicalKrullDim X = n)
    (f : (x : X) → coheight x = p → V) :
    cyclesOfDimension X ((n : ℤ) - p) →ₗ[ℤ] V :=
  (cyclesOfDimensionBasis X _).constr ℤ fun x ↦
    f x ((mem_pointsOfDimension_sub_iff_coheight κ hn x).mp x.property)

/-- The integral point cycle has the prescribed component class. -/
@[simp]
lemma componentClassIntegral_basis (hn : topologicalKrullDim X = n)
    (f : (x : X) → coheight x = p → V) (x : pointsOfDimension X ((n : ℤ) - p)) :
    componentClassIntegral κ hn f (cyclesOfDimensionBasis X _ x) =
      f x ((mem_pointsOfDimension_sub_iff_coheight κ hn x).mp x.property) :=
  (cyclesOfDimensionBasis X _).constr_basis ℤ _ x

variable [Module ℚ V]

/-- Extend the component assignment to the rationalization of the integral cycle group. -/
noncomputable def componentClassLinear (hn : topologicalKrullDim X = n)
    (f : (x : X) → coheight x = p → V) :
    (ℚ ⊗[ℤ] cyclesOfDimension X ((n : ℤ) - p)) →ₗ[ℚ] V :=
  ((cyclesOfDimensionBasis X _).baseChange ℚ).constr ℚ fun x ↦
    f x ((mem_pointsOfDimension_sub_iff_coheight κ hn x).mp x.property)

/-- The rationalized point cycle has the prescribed component class. -/
lemma componentClassLinear_basis (hn : topologicalKrullDim X = n)
    (f : (x : X) → coheight x = p → V) (x : pointsOfDimension X ((n : ℤ) - p)) :
    componentClassLinear κ hn f (1 ⊗ₜ[ℤ] cyclesOfDimensionBasis X _ x) =
      f x ((mem_pointsOfDimension_sub_iff_coheight κ hn x).mp x.property) := by
  rw [← Module.Basis.baseChange_apply]
  exact ((cyclesOfDimensionBasis X _).baseChange ℚ).constr_basis ℚ _ x

/-- The rational class agrees with the integral cycle assignment after scalar extension. -/
@[simp]
lemma componentClassLinear_tmul (hn : topologicalKrullDim X = n)
    (f : (x : X) → coheight x = p → V) (α : cyclesOfDimension X ((n : ℤ) - p)) :
    componentClassLinear κ hn f (1 ⊗ₜ[ℤ] α) = componentClassIntegral κ hn f α := by
  have h : ((componentClassLinear κ hn f).restrictScalars ℤ).comp
      (TensorProduct.mk ℤ ℚ _ 1) = componentClassIntegral κ hn f := by
    apply (cyclesOfDimensionBasis X _).ext
    intro x
    change componentClassLinear κ hn f (1 ⊗ₜ[ℤ] (cyclesOfDimensionBasis X _ x)) = _
    rw [componentClassLinear_basis, componentClassIntegral_basis]
  exact DFunLike.congr_fun h α

/-- The rational extension is determined by its values on integral cycles. -/
lemma componentClassLinear_unique (hn : topologicalKrullDim X = n)
    (f : (x : X) → coheight x = p → V)
    (g : (ℚ ⊗[ℤ] cyclesOfDimension X ((n : ℤ) - p)) →ₗ[ℚ] V)
    (hg : ∀ α, g (1 ⊗ₜ[ℤ] α) = componentClassIntegral κ hn f α) :
    g = componentClassLinear κ hn f := by
  apply ((cyclesOfDimensionBasis X _).baseChange ℚ).ext
  intro x
  rw [Module.Basis.baseChange_apply, hg, componentClassLinear_tmul]

/-- Applying a linear comparison to the component classes commutes with extension to cycles. -/
lemma componentClassLinear_comp {W : Type*} [AddCommGroup W] [Module ℚ W]
    (hn : topologicalKrullDim X = n) (f : (x : X) → coheight x = p → V) (g : V →ₗ[ℚ] W) :
    g.comp (componentClassLinear κ hn f) = componentClassLinear κ hn (fun x hx ↦ g (f x hx)) := by
  apply ((cyclesOfDimensionBasis X _).baseChange ℚ).ext
  intro x
  rw [Module.Basis.baseChange_apply, LinearMap.comp_apply, componentClassLinear_basis,
    componentClassLinear_basis]

/-- The image of the rational extension is the span of the classes assigned to the
codimension-`p` points, in the singleton-span formulation. -/
lemma range_componentClassLinear (hn : topologicalKrullDim X = n)
    (f : (x : X) → coheight x = p → V) :
    LinearMap.range (componentClassLinear κ hn f) =
      sSup {Submodule.span ℚ {f x hx} | (x : X) (hx : coheight x = p)} := by
  rw [componentClassLinear, Module.Basis.constr_range]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    apply le_sSup (show Submodule.span ℚ
      {f x ((mem_pointsOfDimension_sub_iff_coheight κ hn x).mp x.property)} ∈
        {Submodule.span ℚ {f y hy} | (y : X) (hy : coheight y = p)} from
        ⟨x, _, rfl⟩)
    exact Submodule.subset_span (Set.mem_singleton _)
  · refine sSup_le ?_
    rintro _ ⟨x, hx, rfl⟩
    apply Submodule.span_le.mpr
    rintro _ (rfl : _ = _)
    have h : x ∈ pointsOfDimension X ((n : ℤ) - p) :=
      (mem_pointsOfDimension_sub_iff_coheight κ hn x).mpr hx
    exact Submodule.subset_span ⟨⟨x, h⟩, rfl⟩

end ComponentClasses

/-! ### The top dimension -/

section TopDimension

variable {X : Scheme.{u}} {n : ℕ}

/-- On a scheme of dimension at most `n`, the points of dimension `n` are the generic points of the
irreducible components of `X` of dimension `n`: such a point has no proper generization, which
would have larger dimension. -/
lemma mem_pointsOfDimension_iff_of_topologicalKrullDim_le (hX : topologicalKrullDim X ≤ n)
    {x : X} : x ∈ pointsOfDimension X n ↔ x ∈ genericPoints X ∧ height x = n := by
  refine ⟨fun hx ↦ ?_, fun h ↦ mem_pointsOfDimension.mpr ⟨n, h.2, rfl⟩⟩
  obtain ⟨m, hm, hmn⟩ := mem_pointsOfDimension.mp hx
  obtain rfl : m = n := by omega
  refine ⟨mem_genericPoints_of_le_topologicalKrullDim_closure hX ?_, hm⟩
  rw [← height_eq_topologicalKrullDim_closure_singleton, hm]
  norm_cast

/-- On a scheme of dimension at most `n`, taking closures identifies the points of dimension `n`
with the irreducible components of dimension `n`. -/
noncomputable def pointsOfDimensionEquivIrreducibleComponents (hX : topologicalKrullDim X ≤ n) :
    pointsOfDimension X n ≃
      {Z : Set X // Z ∈ irreducibleComponents X ∧ topologicalKrullDim Z = n} :=
  ((Equiv.subtypeEquivRight fun _ ↦ mem_pointsOfDimension_iff_of_topologicalKrullDim_le hX).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm).trans <|
    (genericPoints.equiv.subtypeEquiv fun x ↦ by
      rw [← WithBot.coe_inj, height_eq_topologicalKrullDim_closure_singleton]
      norm_cast).trans (Equiv.subtypeSubtypeEquivSubtypeInter _ _)

/-- The irreducible component of dimension `n` corresponding to a point of dimension `n` is its
closure. -/
@[simp]
lemma coe_pointsOfDimensionEquivIrreducibleComponents_apply (hX : topologicalKrullDim X ≤ n)
    (x : pointsOfDimension X n) :
    (pointsOfDimensionEquivIrreducibleComponents hX x : Set X) = closure {x.val} :=
  (rfl)

/-- The closure of the point of dimension `n` corresponding to an irreducible component of
dimension `n` is that component. -/
@[simp]
lemma closure_pointsOfDimensionEquivIrreducibleComponents_symm_apply
    (hX : topologicalKrullDim X ≤ n)
    (Z : {Z : Set X // Z ∈ irreducibleComponents X ∧ topologicalKrullDim Z = n}) :
    closure {((pointsOfDimensionEquivIrreducibleComponents hX).symm Z : X)} = Z := by
  rw [← coe_pointsOfDimensionEquivIrreducibleComponents_apply hX, Equiv.apply_symm_apply]

variable [IsLocallyNoetherian X]

/-- On a scheme of dimension at most `n`, no nonzero `n`-cycle is rationally equivalent to zero:
there are no integral closed subschemes of dimension `n + 1`. -/
lemma ratEquiv_eq_bot_of_topologicalKrullDim_le (hX : topologicalKrullDim X ≤ n) :
    RatEquiv X n = ⊥ :=
  ratEquiv_eq_bot_of_pointsOfDimension_eq_empty X <|
    Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      obtain ⟨m, hm, hmn⟩ := mem_pointsOfDimension.mp hx
      have := (height_le_topologicalKrullDim x).trans hX
      rw [hm] at this
      norm_cast at this
      omega

/-- On a scheme of dimension at most `n`, the class map of `n`-cycles is injective. -/
lemma cycleClass_injective_of_topologicalKrullDim_le (hX : topologicalKrullDim X ≤ n) :
    Function.Injective (cycleClass : cyclesOfDimension X n → ChowGroup X n) :=
  (injective_iff_map_eq_zero _).mpr fun α hα ↦ by
    rwa [cycleClass_eq_zero_iff, ratEquiv_eq_bot_of_topologicalKrullDim_le hX,
      AddSubgroup.mem_bot] at hα

/-- On a scheme of dimension at most `n`, the class map identifies the `n`-cycles with the Chow
group `CH_n(X)`. -/
noncomputable def cycleClassEquiv (hX : topologicalKrullDim X ≤ n) :
    cyclesOfDimension X n ≃+ ChowGroup X n :=
  .ofBijective cycleClass ⟨cycleClass_injective_of_topologicalKrullDim_le hX,
    cycleClass_surjective⟩

/-- The isomorphism `cycleClassEquiv` is the class map. -/
@[simp]
lemma cycleClassEquiv_apply (hX : topologicalKrullDim X ≤ n) (α : cyclesOfDimension X n) :
    cycleClassEquiv hX α = cycleClass α :=
  (rfl)

/-- The inverse of `cycleClassEquiv` sends the class of an `n`-cycle back to the cycle. -/
@[simp]
lemma cycleClassEquiv_symm_cycleClass (hX : topologicalKrullDim X ≤ n)
    (α : cyclesOfDimension X n) : (cycleClassEquiv hX).symm (cycleClass α) = α :=
  (cycleClassEquiv hX).symm_apply_apply α

namespace ChowGroup

variable [CompactSpace X]

/-- On a quasi-compact scheme of dimension at most `n`, the Chow group `CH_n(X)` is free with
basis the classes of the cycles `[x]` of the points `x` of dimension `n`, that is, the fundamental
classes of the irreducible components of dimension `n`
(`pointsOfDimensionEquivIrreducibleComponents`). -/
noncomputable def basisOfTopologicalKrullDimLE (hX : topologicalKrullDim X ≤ n) :
    Module.Basis (pointsOfDimension X n) ℤ (ChowGroup X n) :=
  (cyclesOfDimensionBasis X n).map (cycleClassEquiv hX).toIntLinearEquiv

/-- The basis vector of `basisOfTopologicalKrullDimLE` at a point `x` is the class of the cycle
`[x]`. -/
@[simp]
lemma basisOfTopologicalKrullDimLE_apply (hX : topologicalKrullDim X ≤ n)
    (x : pointsOfDimension X n) :
    basisOfTopologicalKrullDimLE hX x = cycleClass (cyclesOfDimensionBasis X n x) :=
  (rfl)

/-- The coordinates of the class of a cycle in `basisOfTopologicalKrullDimLE` are its
coefficients. -/
@[simp]
lemma basisOfTopologicalKrullDimLE_repr_cycleClass (hX : topologicalKrullDim X ≤ n)
    (α : cyclesOfDimension X n) (x : pointsOfDimension X n) :
    (basisOfTopologicalKrullDimLE hX).repr (cycleClass α) x = (α : AlgebraicCycle X ℤ) x := by
  simp [basisOfTopologicalKrullDimLE, Module.Basis.map_repr]

/-- On a quasi-compact scheme of dimension at most `n`, the Chow group `CH_n(X)` is a free abelian
group. -/
lemma free_of_topologicalKrullDim_le (hX : topologicalKrullDim X ≤ n) :
    Module.Free ℤ (ChowGroup X n) :=
  .of_basis (basisOfTopologicalKrullDimLE hX)

end ChowGroup

end TopDimension

/-! ### Noetherian schemes -/

section Noetherian

variable {X : Scheme.{u}} {n : ℕ}

/-- A scheme of dimension at most `n` whose underlying space is Noetherian has finitely many points
of dimension `n`, being generic points of its finitely many irreducible components. -/
lemma finite_pointsOfDimension_of_topologicalKrullDim_le [NoetherianSpace X]
    (hX : topologicalKrullDim X ≤ n) : (pointsOfDimension X n).Finite :=
  (genericPoints.finite (NoetherianSpace.finite_irreducibleComponents (X := X))).subset
    fun _ hx ↦ ((mem_pointsOfDimension_iff_of_topologicalKrullDim_le hX).mp hx).1

variable [IsNoetherian X]

/-- On a Noetherian scheme of dimension at most `n`, the Chow group `CH_n(X)` is a finitely
generated abelian group. -/
lemma ChowGroup.finite_of_topologicalKrullDim_le (hX : topologicalKrullDim X ≤ n) :
    Module.Finite ℤ (ChowGroup X n) :=
  have := (finite_pointsOfDimension_of_topologicalKrullDim_le hX).to_subtype
  .of_basis (ChowGroup.basisOfTopologicalKrullDimLE hX)

/-- On a Noetherian scheme of dimension at most `n`, the rank of the Chow group `CH_n(X)` is the
number of points of dimension `n`, that is, of irreducible components of dimension `n`. -/
lemma ChowGroup.finrank_eq_ncard_of_topologicalKrullDim_le (hX : topologicalKrullDim X ≤ n) :
    Module.finrank ℤ (ChowGroup X n) = (pointsOfDimension X n).ncard := by
  rw [Module.finrank_eq_nat_card_basis (ChowGroup.basisOfTopologicalKrullDimLE hX),
    Nat.card_coe_set_eq]

end Noetherian

end TauCeti.AlgebraicGeometry.Chow
