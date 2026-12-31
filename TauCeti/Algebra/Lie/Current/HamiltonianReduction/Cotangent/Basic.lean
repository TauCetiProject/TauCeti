/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.HamiltonianReduction.DrinfeldSokolov
public import TauCeti.Algebra.Lie.Oper.Algebroid
public import TauCeti.RingTheory.LaurentSeries.CoordinateAlgebra.Differential.Value
public import TauCeti.RingTheory.Poisson.CompletedCotangent
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.BilinearForm.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension.Submodule

/-!
# Continuous differentials on opers and the isomonodromy algebroid

Let `𝔤` be a split semisimple Lie algebra over a field `K` of characteristic zero with Borel
subalgebra `𝔟`, positive nilradical `𝔫` and principal `sl₂` triple `(2ρ^∨, e, f)`, let `κ` be a
nondegenerate invariant symmetric form, and let `p` be a basis of `ker (ad e)`. The opers on the
punctured disc have the normal forms `d + A dt` with `A = f + ∑ j, q_j(t) ⊗ p_j`, and the functions
of the tuples `q` of Laurent series carry the Drinfeld–Sokolov bracket
(`TauCeti.CurrentAlgebra.drinfeldSokolovOperPoisson`). So the continuous differentials `ξ` on the
space of opers form a Lie–Rinehart algebra, whose anchor is the Hamiltonian map `ξ ↦ ρ♯ξ`
(`TauCeti.PoissonBracket.CompletedCotangent`).

This file describes this structure at a single oper by the adjoint connection `∇ x = x' + [A, x]`.
It defines a map from the continuous differentials to the fibre

`ker (∇ : 𝔤((t)) / 𝔫((t)) → 𝔤((t)) / 𝔟((t)))`

of the isomonodromy algebroid (`TauCeti.CurrentAlgebra.cotangentToAlgebroidFiber`). Let `x` be a
current with `∇ x ∈ 𝔟((t))`, so that its class lies in the fibre. This class is the image of `ξ`
exactly when the pairings `κ(x, p j)` are the negatives of the components of the value of `ξ` at the
oper, that is, when `-x` acts on the tangent vectors `∑ j, r_j ⊗ p_j` as `ξ` does, by the residue
pairing. The map is surjective, and its kernel consists of the differentials which vanish at the
oper. It intertwines the anchors: the elements of the fibre are infinitesimal gauge transformations,
and `x` changes `A` by `-∇ x = [x, A] - x'`. If the class of `x` is the image of `ξ`, and `∇ x` has
values in `ker (ad e)`, then `-∇ x` is the value at the oper of the Hamiltonian vector field `ρ♯ξ`
(`TauCeti.CurrentAlgebra.evalFirstOrder_eq_of_neg_adConnection_eq_sum_tmul`).

**Signs.** On the space of all connections, the Hamiltonian vector field of a function with gradient
current `X` is `+∇ X`, and the gauge transformation labelled by `x` acts by `-∇ x`. So if `u` is a
function on the opers and `X` is the gradient current at the oper of an extension of `u` which is
invariant on the level set, the image of `du` is the class of `-X`, not of `X`.

Only the anchor is treated here, at one oper with coefficients in `K` at a time. The brackets of the
two algebroids are compared in
`TauCeti.Algebra.Lie.Current.HamiltonianReduction.Cotangent.Bracket`.

**Proof.** That the map is surjective with this kernel is the duality
`IsSl2Triple.algebroidFiberEquiv`. For the anchor, extend functions `u` and `v` on the opers to
functions on connections which are invariant on the level set. The affine Poisson bracket of the
extensions at `d + A dt` is `Res κ(∇ X, Y) dt` for their gradient currents `X` and `Y`. Invariance
says that `∇ X` and `∇ Y` have values in `𝔟`, and since `𝔟` and `𝔫` are orthogonal, the residue
depends only on the classes of `X` and `Y`. This is the formula for `ξ = du`. The general case
follows by continuity.

## Main definitions

* `TauCeti.CurrentAlgebra.cotangentToAlgebroidFiber`: the map from the continuous differentials to
  the algebroid fibre at an oper, semilinear over the evaluation of functions.

## Main results

* `TauCeti.CurrentAlgebra.cotangentToAlgebroidFiber_eq_mk_iff`: the characterization of the map.
* `TauCeti.CurrentAlgebra.cotangentToAlgebroidFiber_surjective`,
  `TauCeti.CurrentAlgebra.cotangentToAlgebroidFiber_eq_zero_iff`: its image and its kernel.
* `TauCeti.CurrentAlgebra.exists_neg_adConnection_eq_sum_tmul_and_cotangentToAlgebroidFiber_eq_mk`:
  every image is the class of a current `x` such that `-∇ x` is tangent to the space of normal
  forms.
* `TauCeti.CurrentAlgebra.cotangentToAlgebroidFiber_d_restrictSlice`: the image of `du` is the class
  of `-X`, where `X` is the gradient current of an invariant extension of `u`.
* `TauCeti.CurrentAlgebra.eval_drinfeldSokolovOperPoisson`: the Drinfeld–Sokolov bracket at an oper
  is `Res κ(x' + [A, x], y) dt`.
* `TauCeti.CurrentAlgebra.eval_completedSharp_drinfeldSokolovOperPoisson`: the Hamiltonian vector
  field of a continuous differential as a residue.
* `TauCeti.CurrentAlgebra.evalFirstOrder_eq_of_neg_adConnection_eq_sum_tmul`: the map intertwines
  the Hamiltonian anchor with the anchor `x ↦ -∇ x` of the isomonodromy algebroid: if `x`
  represents the image of `ξ` and `∇ x` lies in `ker (ad e)((t))`, the value of `ρ♯ξ` at the oper is
  `-∇ x`.

## References

* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, [arXiv:math/0508382](https://arxiv.org/abs/math/0508382), §4.2 and §4.4, for the
  cotangent space of the opers on the punctured disc, and for the isomorphism of the algebroid of
  differentials with the isomonodromy algebroid.
* V. G. Drinfeld and V. V. Sokolov, *Lie algebras and equations of Korteweg–de Vries type*,
  J. Soviet Math. **30** (1985), 1975–2036, for the bracket in terms of gradients.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. **103** (2007),
  §4.2.4 and §8.3.2.
-/

public section

noncomputable section

open Module TrivSqZeroExt
open scoped TensorProduct LaurentSeries

namespace TauCeti.CurrentAlgebra

open LaurentCoordinateAlgebra _root_.LieAlgebra _root_.LieAlgebra.IsKilling

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra

variable {ι ν K 𝔤 : Type*} [Field K] [CharZero K] [LieRing 𝔤] [LieAlgebra K 𝔤]
  [FiniteDimensional K 𝔤] {κ : LinearMap.BilinForm K 𝔤} (hκ : κ.lieInvariant 𝔤) (hκs : κ.IsSymm)

variable (c : Basis ι K 𝔤) (hκb : Function.Bijective κ) {e f : 𝔤}

/-! ### The cotangent space of the opers -/

variable
  [Fintype ν] (p : Basis ν K (ad K 𝔤 e).ker)
  {q : ν → K⸨X⸩} (hq : ∃ N, IsPoleBound q N)

/-- The oper with coordinates `q`, in its Drinfeld–Sokolov normal form. -/
local notation "A_q" => sliceConnection f (fun j ↦ (p j : 𝔤)) q

/-- The adjoint connection `x ↦ x' + [A, x]` of the oper with coordinates `q`. -/
local notation "∇" => LieDerivation.adConnection (vectorFieldDerivation K 𝔤 1) A_q

section Sl2Triple

variable {h : 𝔤} (t : IsSl2Triple h e f)

/-- **Continuous differentials on opers and the algebroid fibre**: the map which sends a continuous
differential `ξ` on the space of opers to the class of a current `x` in the kernel of
`∇ : 𝔤((t)) / 𝔫((t)) → 𝔤((t)) / 𝔟((t))` at the oper with coordinates `q`, where `∇` is the adjoint
connection of the oper. It is defined for an arbitrary `sl₂` triple `(h, e, f)`, with the elements
of weight at least `2` and at least `0` in place of `𝔫` and `𝔟`. For a current `x` such that `∇ x`
has weight at least `0`, so that its class lies in the kernel, this class is the image of `ξ`
exactly when the pairings `κ(x, p j)` are the negatives of the components of the value of `ξ` at `q`
(`TauCeti.CurrentAlgebra.cotangentToAlgebroidFiber_eq_mk_iff`). The class depends only on the value
of `ξ`, and the map is semilinear over the evaluation of functions at `q`.

The sign is the one for which the map intertwines the anchors in the case where the
Drinfeld–Sokolov bracket is defined, that is, for a principal triple in a split semisimple Lie
algebra and a symmetric form `κ`. Then the Hamiltonian vector field of `ξ` has the value `-∇ x` at
the oper, which is the infinitesimal gauge transformation labelled by `x`, for a representative `x`
with `∇ x` in `ker (ad e)((t))`
(`TauCeti.CurrentAlgebra.evalFirstOrder_eq_of_neg_adConnection_eq_sum_tmul`). -/
def cotangentToAlgebroidFiber :
    CompletedDifferential ν K →ₛₗ[(eval (k := K) q hq : LaurentCoordinateAlgebra ν K →+* K)]
      (t.quotientAdConnection (relativeLaurentSeriesDerivation K K)
        (t.sliceConnection_sub_mem_layer_zero (fun j ↦ (p j).property) q)).ker :=
  -((t.algebroidFiberEquiv _ _ hκ hκb p).symm.toLinearMap ∘ₛₗ CompletedDifferential.valueAt q hq)

/-- The pairings of the image of `ξ` with the `p j` are the negatives of the components of the value
of `ξ`. -/
@[simp]
theorem algebroidFiberEquiv_cotangentToAlgebroidFiber (ξ : CompletedDifferential ν K) :
    t.algebroidFiberEquiv _ _ hκ hκb p (cotangentToAlgebroidFiber hκ hκb p hq t ξ) =
      -CompletedDifferential.valueAt q hq ξ := by
  simp [cotangentToAlgebroidFiber]

/-- If the class of the current `x` lies in the kernel of the map induced by `∇`, that is, if `∇ x`
has weight at least `0`, then it is the image of `ξ` if and only if the pairings `κ(x, p j)` are the
negatives of the components of the value of `ξ` at `q`. -/
theorem cotangentToAlgebroidFiber_eq_mk_iff {ξ : CompletedDifferential ν K}
    {x : currentAlgebra K 𝔤} (hx : Submodule.Quotient.mk x ∈
      (t.quotientAdConnection (relativeLaurentSeriesDerivation K K)
        (t.sliceConnection_sub_mem_layer_zero (fun j ↦ (p j).property) q)).ker) :
    cotangentToAlgebroidFiber hκ hκb p hq t ξ = ⟨Submodule.Quotient.mk x, hx⟩ ↔
      ∀ j, κ.baseChange K⸨X⸩ x (1 ⊗ₜ (p j : 𝔤)) = -CompletedDifferential.valueAt q hq ξ j := by
  rw [← (t.algebroidFiberEquiv _ _ hκ hκb p).injective.eq_iff,
    algebroidFiberEquiv_cotangentToAlgebroidFiber, eq_comm, funext_iff]
  simp

/-- If the image of `ξ` is the class of the current `x`, the pairings `κ(x, p j)` are the negatives
of the components of the value of `ξ` at `q`. -/
theorem baseChange_apply_eq_neg_valueAt_of_cotangentToAlgebroidFiber_eq_mk
    {ξ : CompletedDifferential ν K} {x : currentAlgebra K 𝔤}
    (hx : (cotangentToAlgebroidFiber hκ hκb p hq t ξ).val = Submodule.Quotient.mk x) (j : ν) :
    κ.baseChange K⸨X⸩ x (1 ⊗ₜ (p j : 𝔤)) = -CompletedDifferential.valueAt q hq ξ j :=
  (cotangentToAlgebroidFiber_eq_mk_iff hκ hκb p hq t
    (hx ▸ (cotangentToAlgebroidFiber hκ hκb p hq t ξ).property)).1 (Subtype.ext hx) j

/-- **Every element of the algebroid fibre is the class of a continuous differential**. -/
theorem cotangentToAlgebroidFiber_surjective :
    Function.Surjective (cotangentToAlgebroidFiber hκ hκb p hq t) := by
  intro y
  obtain ⟨ξ, hξ⟩ := CompletedDifferential.valueAt_surjective hq
    (-t.algebroidFiberEquiv _ _ hκ hκb p y)
  exact ⟨ξ, (t.algebroidFiberEquiv _ _ hκ hκb p).injective <| by
    rw [algebroidFiberEquiv_cotangentToAlgebroidFiber, hξ, neg_neg]⟩

/-- **The kernel of the map to the algebroid fibre** consists of the continuous differentials
`∑ f_(i,j) dq_(i,j)` whose coefficients vanish at `q`. With
`TauCeti.CurrentAlgebra.cotangentToAlgebroidFiber_surjective` this identifies the quotient of the
module of continuous differentials by these differentials with the algebroid fibre. -/
theorem cotangentToAlgebroidFiber_eq_zero_iff {ξ : CompletedDifferential ν K} :
    cotangentToAlgebroidFiber hκ hκb p hq t ξ = 0 ↔
      ∀ i j, eval q hq (CompletedDifferential.coeff (i, j) ξ) = 0 := by
  rw [← (t.algebroidFiberEquiv _ _ hκ hκb p).map_eq_zero_iff,
    algebroidFiberEquiv_cotangentToAlgebroidFiber, neg_eq_zero, funext_iff]
  refine forall_congr' fun i ↦ ⟨fun h j ↦ ?_, fun h ↦ ?_⟩
  · simpa using congrArg (fun s : K⸨X⸩ ↦ s.coeff (-1 - j)) h
  · ext n
    simp [h]

omit [FiniteDimensional K 𝔤] in
include hκ hκb t in
/-- For every tuple `g` there is a current `y` with the pairings `κ(y, p j) = g j` whose covariant
derivative has values in the centralizer of `e`, which has nonnegative weights. -/
private theorem exists_adConnection_mem_and_forall_baseChange_apply_eq (g : ν → K⸨X⸩) :
    ∃ y, ∇ y ∈ (ad K 𝔤 e).ker.baseChange K⸨X⸩ ∧
      ∇ y ∈ ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange K⸨X⸩ ∧
      ∀ j, κ.baseChange K⸨X⸩ y (1 ⊗ₜ (p j : 𝔤)) = g j := by
  have := Basis.linearEquiv_dual_iff_finiteDimensional.1 ⟨.ofBijective κ hκb⟩
  obtain ⟨y, hy, hyg⟩ := t.exists_adConnection_mem_ker_ad_e_and_forall_baseChange_apply_eq
    (δ := relativeLaurentSeriesDerivation K K)
    (t.sliceConnection_sub_mem_layer_zero (fun j ↦ (p j).property) q) hκ hκb p.linearIndependent g
  rw [← vectorFieldDerivation_one] at hy
  exact ⟨y, hy, Submodule.baseChange_mono K⸨X⸩ t.ker_ad_e_le_layer_zero hy, hyg⟩

/-- **Every element of the algebroid fibre has a representative tangent to the normal forms**: the
image of `ξ` is the class of a current `x` with `-(x' + [A, x]) = ∑ j, r j ⊗ p j` for some tuple
`r`. In the principal case the value at `q` of the Hamiltonian vector field of `ξ` is `r`, by
`TauCeti.CurrentAlgebra.evalFirstOrder_eq_of_neg_adConnection_eq_sum_tmul`. -/
theorem exists_neg_adConnection_eq_sum_tmul_and_cotangentToAlgebroidFiber_eq_mk
    (ξ : CompletedDifferential ν K) :
    ∃ (x : currentAlgebra K 𝔤) (r : ν → K⸨X⸩), -∇ x = ∑ j, r j ⊗ₜ (p j : 𝔤) ∧
      (cotangentToAlgebroidFiber hκ hκb p hq t ξ).val = Submodule.Quotient.mk x := by
  obtain ⟨x, hxe, hx, hxξ⟩ := exists_adConnection_mem_and_forall_baseChange_apply_eq hκ hκb p t
    (q := q) (-CompletedDifferential.valueAt q hq ξ)
  obtain ⟨r, hr, -⟩ := Submodule.existsUnique_eq_sum_tmul_of_mem_baseChange p (neg_mem hxe)
  rw [vectorFieldDerivation_one] at hx
  exact ⟨x, r, hr, congrArg Subtype.val <| (cotangentToAlgebroidFiber_eq_mk_iff hκ hκb p hq t
    ((t.mk_mem_ker_quotientAdConnection_iff _).2 hx)).2 fun j ↦ by rw [hxξ, Pi.neg_apply]⟩

omit [FiniteDimensional K 𝔤] in
include hκ hκb t in
/-- Replacing `y` by another current with the same pairings `κ(y, p j)`, whose covariant derivative
also has nonnegative weights, does not change the residue pairing of `y` with a covariant derivative
which has nonnegative weights. -/
private theorem residueProductPairing_adConnection_congr_right {x y y' : currentAlgebra K 𝔤}
    (hx : ∇ x ∈ ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange K⸨X⸩)
    (hy : ∇ y ∈ ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange K⸨X⸩)
    (hy' : ∇ y' ∈ ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange K⸨X⸩)
    (hp : ∀ j, κ.baseChange K⸨X⸩ y (1 ⊗ₜ (p j : 𝔤)) = κ.baseChange K⸨X⸩ y' (1 ⊗ₜ (p j : 𝔤))) :
    residueProductPairing K 𝔤 κ (∇ x) y = residueProductPairing K 𝔤 κ (∇ x) y' := by
  have := Basis.linearEquiv_dual_iff_finiteDimensional.1 ⟨.ofBijective κ hκb⟩
  -- `y - y'` has weight at least `2`, so it is orthogonal to the elements of nonnegative weight.
  have hsub : ∇ (y - y') ∈ ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange K⸨X⸩ := by
    rw [map_sub]
    exact sub_mem hy hy'
  rw [vectorFieldDerivation_one] at hsub
  have hyy' := (t.mem_baseChange_layer_two_iff
    (t.sliceConnection_sub_mem_layer_zero (fun j ↦ (p j).property) q) hκ hκb p.span_range_coe
      hsub).2 fun j ↦ by rw [map_sub, LinearMap.sub_apply, hp, sub_self]
  rw [← sub_eq_zero, ← map_sub, residueProductPairing_apply_eq_coeff_baseChange,
    hκ.baseChange_apply_eq_zero_of_mem_ofEigenspaceAd_layer (by norm_num) hx hyy',
    HahnSeries.coeff_zero]

end Sl2Triple

/-! ### The principal case: gradient currents of invariant functions -/

variable [IsKilling K 𝔤] {H : LieSubalgebra K 𝔤} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H 𝔤] {b : (rootSystem H).Base}

/-- The currents with values in the Borel subalgebra. -/
local notation "𝔟ₜ" => Submodule.baseChange K⸨X⸩ (LieFiltration.layer
  (LieFiltration.ofEigenspaceAd K
    (Subtype.val (twoWeylVector (RootPairing.flip (rootSystem H)) (RootPairing.Base.flip b)))) 0)

variable (t : IsSl2Triple ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤) e f)

section Gradient

variable [Fintype ι] [DecidableEq ι]

/-- The gradient current at a connection `d + A dt` in the level set, that is, with `A - f` in
`𝔟((t))`, of a function in the normalizer defines an element of the kernel of the map
`𝔤((t)) / 𝔫((t)) → 𝔤((t)) / 𝔟((t))` induced by the adjoint connection. -/
theorem mk_gradientCurrent_mem_ker_quotientAdConnection (hκi : Function.Injective κ)
    {A : currentAlgebra K 𝔤} (hA : A - 1 ⊗ₜ f ∈ 𝔟ₜ) {g : LaurentCoordinateAlgebra ι K}
    (hg : g ∈ (affinePoisson c hκ hκs).normalizer
      (levelIdeal c κ (positiveNilradical H b) (1 ⊗ₜ f))) :
    Submodule.Quotient.mk (gradientCurrent c κ A g) ∈
      (t.quotientAdConnection (relativeLaurentSeriesDerivation K K) hA).ker := by
  rw [t.mk_mem_ker_quotientAdConnection_iff, ← vectorFieldDerivation_one]
  exact adConnection_gradientCurrent_mem_baseChange_layer_zero c hκ hκs hκi hg
    ((mem_levelSet_iff_sub_mem_layer_zero b hκ hκi).2 hA)

/-- **The image of an exact differential is minus the class of a gradient current**: if `g` is a
function on connections which is invariant on the level set and `u` is its restriction to the opers,
the image of `du` is the class of `-X`, where `X` is the gradient current of `g`. -/
theorem cotangentToAlgebroidFiber_d_restrictSlice {g : LaurentCoordinateAlgebra ι K}
    (hg : g ∈ (affinePoisson c hκ hκs).normalizer
      (levelIdeal c κ (positiveNilradical H b) (1 ⊗ₜ f))) :
    cotangentToAlgebroidFiber hκ hκb p hq t
        (LaurentCoordinateAlgebra.d ν K (restrictSlice c κ f (fun j ↦ (p j : 𝔤)) g)) =
      -⟨_, mk_gradientCurrent_mem_ker_quotientAdConnection hκ hκs c t hκb.injective
        (t.sliceConnection_sub_mem_layer_zero (fun j ↦ (p j).property) q) hg⟩ := by
  classical
  rw [← (t.algebroidFiberEquiv _ _ hκ hκb p).injective.eq_iff, map_neg,
    algebroidFiberEquiv_cotangentToAlgebroidFiber, neg_inj]
  ext1 j
  rw [CompletedDifferential.valueAt_d, gradient_restrictSlice, t.algebroidFiberEquiv_mk,
    (LinearMap.BilinForm.isSymm_baseChange K⸨X⸩ hκs).eq]

end Gradient

/-! ### The Hamiltonian anchor -/

/-- **The Drinfeld–Sokolov bracket as a residue**: at the oper with coordinates `q`, let `x` and `y`
be currents whose covariant derivatives have values in the Borel subalgebra and whose pairings with
the `p j` are the gradients of `u` and `v`. Then `{u, v}(q) = Res κ(x' + [A, x], y) dt`. -/
theorem eval_drinfeldSokolovOperPoisson [DecidableEq ν] {u v : LaurentCoordinateAlgebra ν K}
    {x y : currentAlgebra K 𝔤} (hx : ∇ x ∈ 𝔟ₜ) (hy : ∇ y ∈ 𝔟ₜ)
    (hxu : ∀ j, κ.baseChange K⸨X⸩ x (1 ⊗ₜ (p j : 𝔤)) = gradient q hq u j)
    (hyv : ∀ j, κ.baseChange K⸨X⸩ y (1 ⊗ₜ (p j : 𝔤)) = gradient q hq v j) :
    eval q hq (drinfeldSokolovOperPoisson c hκ hκs hκb t p u v) =
      residueProductPairing K 𝔤 κ (∇ x) y := by
  classical
  have := Module.Finite.finite_basis c
  have := Fintype.ofFinite ι
  have hA := (mem_levelSet_iff_sub_mem_layer_zero b hκ hκb.injective).2
    (t.sliceConnection_sub_mem_layer_zero (fun j ↦ (p j).property) q)
  -- The gradient currents of the invariant extensions represent the same classes as `x` and `y`.
  have hmem (w : LaurentCoordinateAlgebra ν K) :=
    adConnection_gradientCurrent_mem_baseChange_layer_zero c hκ hκs hκb.injective
      (extendSlice_mem_normalizer c hκ hκs hκb t p w) hA
  have hgrad (w : LaurentCoordinateAlgebra ν K) (j : ν) :
      κ.baseChange K⸨X⸩ (gradientCurrent c κ A_q (extendSlice c hκb t p w)) (1 ⊗ₜ (p j : 𝔤)) =
        gradient q hq w j := by
    rw [(LinearMap.BilinForm.isSymm_baseChange K⸨X⸩ hκs).eq,
      ← gradient_restrictSlice c κ f (fun j ↦ (p j : 𝔤)) hq, restrictSlice_extendSlice]
  rw [drinfeldSokolovOperPoisson_apply, eval_restrictSlice, evalConnection_affinePoisson]
  -- Replace the second argument by `y`, exchange the arguments, replace the other one by `x`, and
  -- exchange the arguments again.
  calc
    _ = residueProductPairing K 𝔤 κ (∇ (gradientCurrent c κ A_q (extendSlice c hκb t p u))) y :=
      residueProductPairing_adConnection_congr_right hκ hκb p t (hmem u) (hmem v) hy
        fun j ↦ (hgrad v j).trans (hyv j).symm
    _ = -residueProductPairing K 𝔤 κ (∇ y) (gradientCurrent c κ A_q (extendSlice c hκb t p u)) :=
      residueProductPairing_adConnection_left_eq_neg_swap hκ hκs _ _ _
    _ = -residueProductPairing K 𝔤 κ (∇ y) x :=
      congrArg _ <| residueProductPairing_adConnection_congr_right hκ hκb p t hy (hmem u) hx
        fun j ↦ (hgrad u j).trans (hxu j).symm
    _ = residueProductPairing K 𝔤 κ (∇ x) y :=
      (residueProductPairing_adConnection_left_eq_neg_swap hκ hκs _ _ _).symm

/-- **The anchor of a continuous differential as a residue**: let `ξ` be a continuous differential
on the opers and `u` a function on the opers, and let `x` and `y` be currents whose covariant
derivatives have values in the Borel subalgebra and whose pairings with the `p j` are the components
of the values of `ξ` and `du` at `q`. Then the value at `q` of the derivative of `u` along the
Hamiltonian vector field of `ξ` is `Res κ(x' + [A, x], y) dt`. The images of `ξ` and `du` in the
algebroid fibre are the classes of `-x` and `-y`. -/
theorem eval_completedSharp_drinfeldSokolovOperPoisson [DecidableEq ν]
    {ξ : CompletedDifferential ν K} {u : LaurentCoordinateAlgebra ν K} {x y : currentAlgebra K 𝔤}
    (hx : ∇ x ∈ 𝔟ₜ) (hy : ∇ y ∈ 𝔟ₜ)
    (hxξ : ∀ j, κ.baseChange K⸨X⸩ x (1 ⊗ₜ (p j : 𝔤)) = CompletedDifferential.valueAt q hq ξ j)
    (hyu : ∀ j, κ.baseChange K⸨X⸩ y (1 ⊗ₜ (p j : 𝔤)) = gradient q hq u j) :
    eval q hq ((drinfeldSokolovOperPoisson c hκ hκs hκb t p).completedSharp
        (continuous_drinfeldSokolovOperPoisson c hκ hκs hκb t p) ξ u) =
      residueProductPairing K 𝔤 κ (∇ x) y := by
  -- Choose `y` such that its covariant derivative lies in the centralizer of `e`.
  obtain ⟨y', hye, hy', hyy'⟩ := exists_adConnection_mem_and_forall_baseChange_apply_eq hκ hκb p t
    (q := q) (gradient q hq u)
  obtain ⟨s, hs, -⟩ := Submodule.existsUnique_eq_sum_tmul_of_mem_baseChange p hye
  have hres (z : currentAlgebra K 𝔤) : residueProductPairing K 𝔤 κ (∇ z) y' =
      ∑ j, LaurentSeries.residueProductPairing K
        (κ.baseChange K⸨X⸩ z (1 ⊗ₜ (p j : 𝔤))) (-s j) := by
    rw [residueProductPairing_adConnection_left hκ, hs, map_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [residueProductPairing_tmul_right, map_neg]
  rw [residueProductPairing_adConnection_congr_right hκ hκb p t hx hy hy'
    fun j ↦ (hyu j).trans (hyy' j).symm, hres]
  simp only [hxξ]
  -- It suffices to consider the differentials `dq_(i,j)`.
  refine PoissonBracket.eval_completedSharp_eq_sum_residueProductPairing _ _ hq (fun i j ↦ ?_) ξ
  obtain ⟨z, -, hz, hzz⟩ := exists_adConnection_mem_and_forall_baseChange_apply_eq hκ hκb p t
    (q := q) (gradient (k := K) q hq (coord i j))
  rw [eval_drinfeldSokolovOperPoisson hκ hκs c hκb p hq t hz hy' hzz hyy', hres]
  simp only [hzz, gradient_coord]
  refine (Fintype.sum_eq_single i fun i' hi ↦ by simp [hi]).trans ?_
  simp [LaurentSeries.residueProductPairing_apply, HahnSeries.coeff_single_mul]

/-- **The map to the algebroid fibre intertwines the anchors**: let `x` be a current whose class is
the image of the continuous differential `ξ` in the algebroid fibre at the oper `d + A dt` with
coordinates `q`. Assume that the infinitesimal gauge transformation by `x` is tangent to the space
of normal forms, `-(x' + [A, x]) = ∑ j, r j ⊗ p j`, so that it defines the tangent vector `r` at
`q`. Then the Hamiltonian vector field `ρ♯ξ` of
the Drinfeld–Sokolov bracket has the value `r` at `q`: `u(q + ε r) = u(q) + ε (ρ♯ξ)(u)(q)` for all
functions `u` on the opers. -/
theorem evalFirstOrder_eq_of_neg_adConnection_eq_sum_tmul {ξ : CompletedDifferential ν K}
    {x : currentAlgebra K 𝔤} {r : ν → K⸨X⸩} (hr : ∃ N, IsPoleBound r N)
    (hx : -∇ x = ∑ j, r j ⊗ₜ (p j : 𝔤))
    (hxξ : (cotangentToAlgebroidFiber hκ hκb p hq t ξ).val = Submodule.Quotient.mk x)
    (u : LaurentCoordinateAlgebra ν K) :
    LaurentCoordinateAlgebra.evalFirstOrder q r hq hr u = inl (eval q hq u) +
      inr (eval q hq ((drinfeldSokolovOperPoisson c hκ hκs hκb t p).completedSharp
        (continuous_drinfeldSokolovOperPoisson c hκ hκs hκb t p) ξ u)) := by
  classical
  obtain ⟨y, -, hy, hyu⟩ := exists_adConnection_mem_and_forall_baseChange_apply_eq hκ hκb p t
    (q := q) (gradient q hq u)
  -- The pairings of `-x` are the components of the value of `ξ`.
  rw [← map_neg] at hx
  have hx' : ∇ (-x) ∈ 𝔟ₜ := hx ▸ sum_mem fun j _ ↦
    Submodule.tmul_mem_baseChange_of_mem _ (t.ker_ad_e_le_layer_zero (p j).property)
  have hxp := baseChange_apply_eq_neg_valueAt_of_cotangentToAlgebroidFiber_eq_mk hκ hκb p hq t hxξ
  rw [eval_completedSharp_drinfeldSokolovOperPoisson hκ hκs c hκb p hq t hx' hy
      (fun j ↦ by rw [map_neg, LinearMap.neg_apply, hxp, neg_neg]) hyu, hx,
    (isSymm_residueProductPairing K 𝔤 hκs).eq, map_sum]
  ext
  · simp
  · simp only [snd_evalFirstOrder_eq_sum_residueProductPairing, residueProductPairing_tmul_right,
      hyu, snd_add, snd_inl, snd_inr, zero_add]

end TauCeti.CurrentAlgebra
