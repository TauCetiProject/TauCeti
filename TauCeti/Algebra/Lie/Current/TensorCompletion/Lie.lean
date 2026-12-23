/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.TensorCompletion.Basic
public import TauCeti.Algebra.Lie.HahnModule.Topology
import TauCeti.Algebra.Lie.BaseChange.HahnModule

/-!
# The Lie bracket on completed tensor currents

The order subspaces of Laurent currents need not be Lie ideals. In particular, taking
the bracket of arbitrary representatives at order `n` need not give a well-defined
class at that order. Instead, the coefficient homeomorphism
`TauCeti.CurrentAlgebra.orderCompletionEquivHahnModule` transports the convolution
bracket to the inverse limit. Its restriction to tensors agrees with scalar extension
by `HahnModule.tensorProductLieHom`, and density makes it the unique continuous extension.

For a prescribed output order, the poles of the two inputs determine how far to lift
their representatives. This works for arbitrary coefficient Lie algebras, even when
the completed currents cannot all be expressed as finite sums of tensors.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, §1.3.1, for the order
  topology on currents in finite dimension.
-/

public section

noncomputable section

open Topology

namespace TauCeti.CurrentAlgebra

-- Use the coefficientwise scalar action, as in the tensor-current comparison.
attribute [local instance 1100] HahnSeries.instAlgebra

section LieRing

variable (R L : Type*) [CommRing R] [LieRing L] [Module R L]

/-- The bracket of compatible families corresponds to coefficient convolution. -/
instance orderCompletionBracket :
    Bracket (currentOrderTower R L).lim (currentOrderTower R L).lim where
  bracket x y := (orderCompletionEquivHahnModule R L).symm
    ⁅orderCompletionEquivHahnModule R L x, orderCompletionEquivHahnModule R L y⁆

/-- The coefficient homeomorphism preserves the bracket. -/
@[simp]
theorem orderCompletionEquivHahnModule_lie (x y : (currentOrderTower R L).lim) :
    orderCompletionEquivHahnModule R L ⁅x, y⁆ =
      ⁅orderCompletionEquivHahnModule R L x, orderCompletionEquivHahnModule R L y⁆ :=
  (orderCompletionEquivHahnModule R L).apply_symm_apply _

/-- Forming compatible order classes preserves the bracket. -/
@[simp]
theorem hahnModuleToOrderCompletion_lie (x y : _root_.HahnModule ℤ R L) :
    hahnModuleToOrderCompletion R L ⁅x, y⁆ =
      ⁅hahnModuleToOrderCompletion R L x, hahnModuleToOrderCompletion R L y⁆ := by
  apply (orderCompletionEquivHahnModule R L).injective
  simp only [← orderCompletionEquivHahnModule_symm_apply, orderCompletionEquivHahnModule_lie,
    ContinuousLinearEquiv.apply_symm_apply]

/-- The convolution bracket makes the order completion a Lie ring. -/
instance orderCompletionLieRing : LieRing (currentOrderTower R L).lim where
  add_lie x y z := by
    apply (orderCompletionEquivHahnModule R L).injective
    simp [add_lie]
  lie_add x y z := by
    apply (orderCompletionEquivHahnModule R L).injective
    simp [lie_add]
  lie_self x := by
    apply (orderCompletionEquivHahnModule R L).injective
    simp
  leibniz_lie x y z := by
    apply (orderCompletionEquivHahnModule R L).injective
    simp only [orderCompletionEquivHahnModule_lie, map_add]
    exact leibniz_lie _ _ _

/-- Joint continuity of the bracket for the inverse limit topology. -/
theorem continuous_lie_orderCompletion :
    Continuous fun p : (currentOrderTower R L).lim × (currentOrderTower R L).lim ↦
      ⁅p.1, p.2⁆ := by
  let e := orderCompletionEquivHahnModule R L
  exact e.symm.continuous.comp ((HahnModule.continuous_lie R L).comp
    ((e.continuous.comp continuous_fst).prodMk (e.continuous.comp continuous_snd)))

end LieRing

variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The Lie algebra of completed currents, with the original inverse limit module structure. -/
instance orderCompletionLieAlgebra : LieAlgebra R (currentOrderTower R L).lim where
  lie_smul r x y := by
    apply (orderCompletionEquivHahnModule R L).injective
    simp [lie_smul]

/-- The coefficient homeomorphism as a Lie algebra equivalence. -/
def orderCompletionLieEquivHahnModule :
    (currentOrderTower R L).lim ≃ₗ⁅R⁆ _root_.HahnModule ℤ R L where
  __ := (orderCompletionEquivHahnModule R L).toLinearEquiv
  map_lie' := orderCompletionEquivHahnModule_lie R L _ _

@[simp]
theorem orderCompletionLieEquivHahnModule_apply (x : (currentOrderTower R L).lim) :
    orderCompletionLieEquivHahnModule R L x = orderCompletionEquivHahnModule R L x :=
  (rfl)

@[simp]
theorem orderCompletionLieEquivHahnModule_symm_apply (x : _root_.HahnModule ℤ R L) :
    (orderCompletionLieEquivHahnModule R L).symm x = hahnModuleToOrderCompletion R L x :=
  orderCompletionEquivHahnModule_symm_apply R L x

/-- The Lie homomorphism sending a tensor current to its compatible quotient classes. -/
def toOrderCompletion : currentAlgebra R L →ₗ⁅R⁆ (currentOrderTower R L).lim where
  __ := ModuleTower.toLimQuotients _ (orderSubmodule_natCast_antitone R L)
  map_lie' {x y} := by
    apply (orderCompletionEquivHahnModule R L).injective
    simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, orderCompletionEquivHahnModule_lie,
      orderCompletionEquivHahnModule_toLimQuotients]
    simpa only [_root_.HahnModule.tensorProductLieHom_apply] using
      (_root_.HahnModule.tensorProductLieHom ℤ R L).map_lie x y

@[simp]
theorem coe_toOrderCompletion :
    ⇑(toOrderCompletion R L) =
      ModuleTower.toLimQuotients _ (orderSubmodule_natCast_antitone R L) :=
  (rfl)

/-- The tensor-current Lie homomorphism factors through the coefficient comparison. -/
theorem toOrderCompletion_eq_comp :
    ⇑(toOrderCompletion R L) =
      hahnModuleToOrderCompletion R L ∘ _root_.HahnModule.tensorProductToHahnModule ℤ R L := by
  funext u
  simp

/-- The Lie homomorphism to the completion induces the order topology on tensor currents. -/
theorem isInducing_toOrderCompletion : IsInducing (toOrderCompletion R L) := by
  rw [toOrderCompletion_eq_comp]
  exact (isInducing_hahnModuleToOrderCompletion R L).comp
    (isInducing_tensorProductToHahnModule R L)

/-- The tensor-current map into the inverse limit is a uniform embedding for free coefficients. -/
theorem isUniformEmbedding_toOrderCompletion [Module.Free R L] :
    IsUniformEmbedding (toOrderCompletion R L) := by
  rw [toOrderCompletion_eq_comp]
  exact (isUniformEmbedding_hahnModuleToOrderCompletion R L).comp
    (isUniformEmbedding_tensorProductToHahnModule R L)

/-- For free coefficients the tensor-current Lie homomorphism fills the completion
exactly in finite rank. -/
theorem toOrderCompletion_surjective_iff [Module.Free R L] :
    Function.Surjective (toOrderCompletion R L) ↔ Module.Finite R L := by
  rw [← EquivLike.comp_surjective (toOrderCompletion R L) (orderCompletionEquivHahnModule R L)]
  simpa only [Function.comp_def, coe_toOrderCompletion,
    orderCompletionEquivHahnModule_toLimQuotients]
    using (_root_.HahnModule.tensorProductToHahnModule_int_surjective_iff (R := R) (V := L))

/-- Tensor currents are dense in the inverse limit. -/
theorem denseRange_toOrderCompletion : DenseRange (toOrderCompletion R L) := by
  rw [coe_toOrderCompletion]
  exact ModuleTower.denseRange_toLimQuotients _ _

/-- Agreement on tensor currents determines the continuous bracket on the completion.
No bilinearity assumption on the candidate operation is needed. -/
theorem eq_lie_orderCompletion
    {b : (currentOrderTower R L).lim × (currentOrderTower R L).lim →
      (currentOrderTower R L).lim} (hb : Continuous b)
    (h : ∀ u v : currentAlgebra R L,
      b (toOrderCompletion R L u, toOrderCompletion R L v) = toOrderCompletion R L ⁅u, v⁆) :
    b = fun p ↦ ⁅p.1, p.2⁆ := by
  have hd := denseRange_toOrderCompletion R L
  apply (hd.prodMap hd).equalizer hb (continuous_lie_orderCompletion R L)
  funext ⟨u, v⟩
  exact (h u v).trans ((toOrderCompletion R L).map_lie u v)

/-! ### Computing the bracket at a finite cutoff -/

variable {R L}

/-- The order-`n` coordinate of a tensor current is its quotient class. -/
theorem limπ_toOrderCompletion (n : ℕ) (u : currentAlgebra R L) :
    (currentOrderTower R L).limπ n (toOrderCompletion R L u) =
      ModuleTower.quotientsπ _ (orderSubmodule_natCast_antitone R L) n u := by
  simp

/-- To compute the bracket below order `n`, take representatives modulo orders
`M` and `N`. The three inequalities bound the two cross terms and the bracket
of the errors, allowing different precisions for the two inputs. -/
theorem limπ_lie_eq_quotientsπ_lie {n M N : ℕ} {r s : ℤ}
    {x y : (currentOrderTower R L).lim} {u v : currentAlgebra R L}
    (hx : orderCompletionEquivHahnModule R L x ∈ HahnModule.lattice R L r)
    (hy : orderCompletionEquivHahnModule R L y ∈ HahnModule.lattice R L s)
    (hu : ModuleTower.quotientsπ _ (orderSubmodule_natCast_antitone R L) M u =
      (currentOrderTower R L).limπ M x)
    (hv : ModuleTower.quotientsπ _ (orderSubmodule_natCast_antitone R L) N v =
      (currentOrderTower R L).limπ N y)
    (hM : (n : ℤ) ≤ M + s) (hN : (n : ℤ) ≤ r + N) (hMN : n ≤ M + N) :
    (currentOrderTower R L).limπ n ⁅x, y⁆ =
      ModuleTower.quotientsπ _ (orderSubmodule_natCast_antitone R L) n ⁅u, v⁆ := by
  have agree {k : ℕ} {a b : (currentOrderTower R L).lim} :
      (currentOrderTower R L).limπ k a = (currentOrderTower R L).limπ k b ↔
        orderCompletionEquivHahnModule R L a - orderCompletionEquivHahnModule R L b ∈
          HahnModule.lattice R L k := by
    rw [← map_sub, orderCompletionEquivHahnModule_mem_lattice_iff, map_sub, sub_eq_zero]
  have hu' := agree.mp ((limπ_toOrderCompletion M u).trans hu)
  have hv' := agree.mp ((limπ_toOrderCompletion N v).trans hv)
  rw [← limπ_toOrderCompletion, LieHom.map_lie, eq_comm, agree]
  simp only [orderCompletionEquivHahnModule_lie]
  have h := HahnModule.lie_add_sub_lie_mem_lattice R L hx hy hu' hv'
  have hbound : (n : ℤ) ≤ min (M + s) (min (r + N) ((M : ℤ) + N)) := by omega
  simpa only [add_sub_cancel] using HahnModule.lattice_antitone R L hbound h

/-- Every output stage can be computed by bracketing arbitrary representatives at one
sufficiently high input stage. The stage can depend on both completed currents. -/
theorem exists_limπ_lie_eq_quotientsπ_lie (x y : (currentOrderTower R L).lim) (n : ℕ) :
    ∃ m : ℕ, ∀ u v : currentAlgebra R L,
      ModuleTower.quotientsπ _ (orderSubmodule_natCast_antitone R L) m u =
        (currentOrderTower R L).limπ m x →
      ModuleTower.quotientsπ _ (orderSubmodule_natCast_antitone R L) m v =
        (currentOrderTower R L).limπ m y →
      (currentOrderTower R L).limπ n ⁅x, y⁆ =
        ModuleTower.quotientsπ _ (orderSubmodule_natCast_antitone R L) n ⁅u, v⁆ := by
  obtain ⟨r, hr⟩ : ∃ r : ℤ, orderCompletionEquivHahnModule R L x ∈ HahnModule.lattice R L r :=
    ⟨_, _root_.HahnModule.mem_lattice_order R L _⟩
  obtain ⟨s, hs⟩ : ∃ s : ℤ, orderCompletionEquivHahnModule R L y ∈ HahnModule.lattice R L s :=
    ⟨_, _root_.HahnModule.mem_lattice_order R L _⟩
  refine ⟨n + (-min r s).toNat, fun u v hu hv ↦ ?_⟩
  exact limπ_lie_eq_quotientsπ_lie hr hs hu hv (by omega) (by omega) (by omega)

end TauCeti.CurrentAlgebra
