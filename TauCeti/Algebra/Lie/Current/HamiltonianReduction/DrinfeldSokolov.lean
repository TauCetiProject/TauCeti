/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Algebra.Equiv
public import TauCeti.Algebra.Lie.Current.Cotangent
public import TauCeti.Algebra.Lie.Current.HamiltonianReduction.Invariance
import Mathlib.Algebra.CharZero.Infinite
import TauCeti.Topology.Algebra.Ring.Ideal

/-!
# The Drinfeld–Sokolov bracket on functions on opers

Let `𝔤` be a split semisimple Lie algebra over a field `K` of characteristic zero with Borel
subalgebra `𝔟`, positive nilradical `𝔫` and principal `sl₂` triple `(2ρ^∨, e, f)`, and let `κ` be a
nondegenerate invariant symmetric form. The Drinfeld–Sokolov reduction is the Hamiltonian reduction
of the space of connections `d + A dt` with the affine Poisson bracket by `𝔫((t))`, at the level
`d + (f + 𝔟((t))) dt`. This file computes the reduced algebra
`TauCeti.CurrentAlgebra.DrinfeldSokolovAlgebra`.

Every connection in the level set is carried by a unique gauge transformation from `𝔫((t))` to its
Drinfeld–Sokolov normal form `d + (f + ∑ j, q_j(t) ⊗ p_j) dt`, for a basis `p` of `ker (ad e)`. The
Laurent series `q_j` are the coordinates of the oper defined by the connection. If `𝔤` is the Lie
algebra of a group of adjoint type, the algebra `TauCeti.LaurentCoordinateAlgebra ν K` of functions
of the `q_j` is the topological algebra of functions on the opers for this group on the trivial
torsor over the punctured disc: its continuous characters are the isomorphism classes of these opers
(`IsSl2Triple.operCharacterEquiv` in `TauCeti.Algebra.AlgebraicGroup.Oper.FunctionAlgebra`). This
identification is not used in the proofs. The main result
(`TauCeti.CurrentAlgebra.drinfeldSokolovEquiv`) is that restriction of functions to the slice
`d + (f + ker (ad e)((t))) dt` is an isomorphism of topological algebras from the reduced algebra to
the functions on opers. It transports the reduced Poisson bracket to a jointly continuous Poisson
bracket on the functions on opers, the **Drinfeld–Sokolov bracket**
(`TauCeti.CurrentAlgebra.drinfeldSokolovOperPoisson`): to compute `{h₁, h₂}`, extend `h₁` and `h₂`
to functions on the level set which are invariant under `𝔫((t))`, take the affine Poisson bracket of
the extensions, and restrict to the slice.

For `PGL₂` there is also the bracket `TauCeti.ProjectiveGeneralLinear.completedOperPoisson`, which
is defined by an explicit formula in the single coordinate. In rank one, for the coordinate `q` of
the normal form `d + (f + q(t) ⊗ e) dt`, that is, for the basis `e` of `ker (ad e)`, the two agree
up to the factor `κ(f, e)⁻¹`; see `TauCeti.Algebra.Lie.Current.HamiltonianReduction.Virasoro`.

**Proof.** The value of the invariant extension of `h` at a connection is the value of `h` at the
Drinfeld–Sokolov coordinates of the connection. These coordinates are defined over every commutative
`K`-algebra and are natural, so by evaluation at the generic connections they define a continuous
homomorphism of coordinate algebras (`TauCeti.CurrentAlgebra.extendSlice`). Invariance of the normal
form over the dual numbers shows that its values lie in the normalizer of the ideal of the level
set. Conversely, a function in the normalizer is invariant on the level set under the gauge
transformations by the exponentials of the elements of `𝔫((t))`
(`TauCeti.CurrentAlgebra.evalConnection_expGauge_of_mem_normalizer`). If it vanishes on the slice,
it vanishes on the level set, and then it lies in the ideal
(`TauCeti.CurrentAlgebra.mem_levelIdeal_iff_forall_evalConnection_eq_zero`).

## Main definitions

* `TauCeti.CurrentAlgebra.restrictSlice`: restriction of functions on connections to a slice.
* `TauCeti.CurrentAlgebra.extendSlice`: the invariant extension of functions on the slice.
* `TauCeti.CurrentAlgebra.drinfeldSokolovEquiv`: the isomorphism of the Drinfeld–Sokolov reduced
  algebra with the algebra of functions on opers.
* `TauCeti.CurrentAlgebra.drinfeldSokolovOperPoisson`: the Drinfeld–Sokolov bracket on functions
  on opers.

## Main results

* `TauCeti.CurrentAlgebra.evalFirstOrder_restrictSlice`: the first variations of the restriction of
  a function to a slice.
* `TauCeti.CurrentAlgebra.gradient_restrictSlice`,
  `TauCeti.CurrentAlgebra.valueDeriv_d_restrictSlice`: the gradient of the restriction of a function
  to a slice, and its derivative along the slice.
* `TauCeti.CurrentAlgebra.extendSlice_restrictSlice_sub_mem_levelIdeal`: an invariant function
  agrees on the level set with the invariant extension of its restriction to the slice.
* `TauCeti.CurrentAlgebra.eval_drinfeldSokolovEquiv`: the value of a class at a connection in the
  level set is the value of the corresponding function at the Drinfeld–Sokolov coordinates.
* `TauCeti.CurrentAlgebra.evalConnection_normalForm_of_mem_normalizer`: invariant functions have the
  same value at a connection in the level set and at its normal form.
* `TauCeti.CurrentAlgebra.drinfeldSokolovOperPoisson_restrictSlice`,
  `TauCeti.CurrentAlgebra.eq_drinfeldSokolovOperPoisson`: the bracket of the restrictions of
  invariant functions is the restriction of their bracket, and this characterizes the
  Drinfeld–Sokolov bracket.
* `TauCeti.CurrentAlgebra.continuous_drinfeldSokolovOperPoisson`: the bracket is jointly continuous.

## References

* V. G. Drinfeld and V. V. Sokolov, *Lie algebras and equations of Korteweg–de Vries type*,
  J. Soviet Math. **30** (1985), 1975–2036.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. **103** (2007),
  §4.2.4 and §8.3.2.
* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, §4.3.
-/

public section

noncomputable section

open Module TrivSqZeroExt
open scoped TensorProduct LaurentSeries

namespace TauCeti.CurrentAlgebra

open LaurentCoordinateAlgebra _root_.LieAlgebra _root_.LieAlgebra.IsKilling

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra

/-! ### Restriction to a slice -/

section Restrict

variable {ι ν K 𝔤 S : Type*} [CommRing K] [LieRing 𝔤] [LieAlgebra K 𝔤] [Fintype ν] [CommRing S]
  [Algebra K S]
  (c : Basis ι K 𝔤) (κ : LinearMap.BilinForm K 𝔤) (f : 𝔤) (p : ν → 𝔤)

/-- **Restriction of functions on connections to the slice** `d + (f + ∑ j, q j ⊗ p j) dt`, as
functions of the tuple `q` of Laurent series. -/
def restrictSlice : LaurentCoordinateAlgebra ι K →ₐ[K] LaurentCoordinateAlgebra ν K :=
  pullback (fun N ↦ connectionCoordinates c κ (sliceConnection f p (genericTuple ν K N)))
    (fun _ ↦ exists_isPoleBound_connectionCoordinates c κ _) fun N i ↦ by
      rw [← connectionCoordinates_map, map_sliceConnection]
      simp [HahnSeries.mapAlgHom_apply]

/-- **The restrictions of the coordinates to the slice** are affine linear in the coordinates of the
slice: `q_(i,j)` restricts to `δ_(j,0) κ(f, c i) + ∑ l, κ(p l, c i) q_(l,j)`. -/
@[simp]
theorem restrictSlice_coord (i : ι) (j : ℤ) :
    restrictSlice c κ f p (coord i j) =
      algebraMap K _ (if j = 0 then κ f (c i) else 0) + ∑ l, κ (p l) (c i) • coord l j := by
  ext N : 1
  rw [restrictSlice, proj_pullback, eval_coord, sliceConnection_def, map_add, map_add,
    AlgHom.commutes]
  split_ifs with hj <;> simp [HahnSeries.coeff_one, MvPolynomial.smul_eq_C_mul, hj]

/-- Restriction to the slice is continuous. -/
theorem continuous_restrictSlice : Continuous (restrictSlice c κ f p) :=
  continuous_pullback _ _ _

/-- The value of the restriction of `g` at `q` is the value of `g` at the connection
`d + (f + ∑ j, q j ⊗ p j) dt`. -/
@[simp]
theorem eval_restrictSlice (q : ν → S⸨X⸩) (hq : ∃ N, IsPoleBound q N)
    (g : LaurentCoordinateAlgebra ι K) :
    eval q hq (restrictSlice c κ f p g) = evalConnection c κ (sliceConnection f p q) g := by
  obtain ⟨N, hN⟩ := id hq
  rw [restrictSlice, eval_pullback _ _ _ hq hN]
  refine (AlgHom.congr_fun (evalConnection_eq_eval c κ (funext fun i ↦ ?_) _) g).symm
  rw [← connectionCoordinates_map, map_sliceConnection]
  simp only [HahnSeries.mapAlgHom_apply, map_stageEval_genericTuple hN]

/-- **First-order deformations in the slice**: the value of the restriction of `g` at the
first-order deformation `q + ε u` is the value of `g` at the deformation of the connection
`d + (f + ∑ j, q j ⊗ p j) dt` in the direction `∑ j, u j ⊗ p j`. -/
@[simp]
theorem evalFirstOrder_restrictSlice (q u : ν → K⸨X⸩) (g : LaurentCoordinateAlgebra ι K) :
    LaurentCoordinateAlgebra.evalFirstOrder q u (exists_isPoleBound _) (exists_isPoleBound _)
        (restrictSlice c κ f p g) =
      evalFirstOrder c κ (sliceConnection f p q) (∑ j, u j ⊗ₜ p j) g := by
  rw [evalFirstOrder_def]
  refine evalFirstOrder_apply_eq_evalFirstOrder _ _ _ _ (continuous_restrictSlice c κ f p)
    (fun i j ↦ ?_) g
  by_cases hj : j = 0 <;> ext <;>
    simp [sliceConnection_def, HahnSeries.coeff_one, hj, mul_comm, algebraMap_eq_inl',
      fst_sum, snd_sum]

/-- **The gradient of the restriction to the slice**: the gradient at `q` of the restriction of `g`
consists of the pairings `κ(p j, X)` of the vectors `p j` with the gradient current `X` of `g` at
the connection `d + (f + ∑ j, q j ⊗ p j) dt`. The form `κ` need not be symmetric. -/
theorem gradient_restrictSlice [Fintype ι] [DecidableEq ι] [DecidableEq ν]
    {q : ν → K⸨X⸩} (hq : ∃ N, IsPoleBound q N) (g : LaurentCoordinateAlgebra ι K) (j : ν) :
    gradient q hq (restrictSlice c κ f p g) j =
      κ.baseChange K⸨X⸩ (1 ⊗ₜ p j) (gradientCurrent c κ (sliceConnection f p q) g) := by
  ext n
  -- The coefficient of `tⁿ` is the linear term for the deformation of `q j` by `t^(-1-n)`.
  have hsum : ∑ i, (Pi.single j (HahnSeries.single (-1 - n) 1) : ν → K⸨X⸩) i ⊗ₜ[K] p i =
      HahnSeries.single (-1 - n) 1 ⊗ₜ p j := by
    rw [Fintype.sum_eq_single j fun i hi ↦ by simp [hi], Pi.single_eq_same]
  rw [coeff_gradient, evalFirstOrder_restrictSlice, hsum,
    snd_evalFirstOrder_eq_residueProductPairing_gradientCurrent,
    residueProductPairing_apply_eq_coeff_baseChange, TensorProduct.tmul_eq_smul_one_tmul]
  simp [HahnSeries.coeff_single_mul]

/-- The coefficients of the differential of the restriction of `g` to the slice
`d + (f + ∑ j, q j ⊗ p j) dt` are combinations of the restrictions of the coefficients of `dg`. -/
theorem coeff_d_restrictSlice [Fintype ι] (g : LaurentCoordinateAlgebra ι K) (j : ν) (m : ℤ) :
    CompletedDifferential.coeff (j, m) (d ν K (restrictSlice c κ f p g)) =
      ∑ i, κ (p j) (c i) •
        restrictSlice c κ f p (CompletedDifferential.coeff (i, m) (d ι K g)) := by
  classical
  have hρ := continuous_restrictSlice c κ f p
  -- both sides are continuous derivations in `g`, so it suffices to compare them on coordinates
  refine congrFun (Continuous.ext_on dense_adjoin_range_coord
    (f := fun g ↦ CompletedDifferential.coeff (j, m) (d ν K (restrictSlice c κ f p g)))
    (g := fun g ↦ ∑ i, κ (p j) (c i) •
      restrictSlice c κ f p (CompletedDifferential.coeff (i, m) (d ι K g)))
    ((CompletedDifferential.continuous_coeff _).comp (continuous_d.comp hρ))
    (continuous_finsetSum _ fun i _ ↦ (hρ.comp ((CompletedDifferential.continuous_coeff _).comp
      continuous_d)).const_smul (κ (p j) (c i))) fun g hg ↦ ?_) g
  dsimp only
  induction hg using Algebra.adjoin_induction with
  | mem _ hg =>
    obtain ⟨⟨i, n⟩, rfl⟩ := hg
    by_cases hm : m = n <;> simp [coeff_d_coord, hm, apply_ite (restrictSlice c κ f p),
      Algebra.smul_def]
  | algebraMap a => simp
  | add g g' _ _ hg hg' => simp only [map_add, hg, hg', smul_add, Finset.sum_add_distrib]
  | mul g g' _ _ hg hg' =>
    simp only [map_mul, Derivation.leibniz, map_add, map_smul, hg, hg', smul_eq_mul, smul_add,
      Finset.sum_add_distrib, Finset.mul_sum, mul_smul_comm]

/-- **The derivative of the value of the differential of a restriction**: at `q`, in the direction
`u`, it consists of the pairings of the vectors `p j` with the derivative of the gradient current of
`g` at `d + (f + ∑ j, q j ⊗ p j) dt` in the direction `∑ j, u j ⊗ p j`. -/
theorem valueDeriv_d_restrictSlice [Fintype ι] {q u : ν → K⸨X⸩}
    (hq : ∃ N, IsPoleBound q N) (hu : ∃ N, IsPoleBound u N) (g : LaurentCoordinateAlgebra ι K)
    (j : ν) :
    CompletedDifferential.valueDeriv q hq u hu (d ν K (restrictSlice c κ f p g)) j =
      κ.baseChange K⸨X⸩ (1 ⊗ₜ p j) (differentialCurrentDeriv c κ (sliceConnection f p q)
        (∑ j, u j ⊗ₜ p j) (d ι K g)) := by
  ext n
  rw [CompletedDifferential.coeff_valueDeriv, coeff_d_restrictSlice, map_sum, snd_sum,
    differentialCurrentDeriv_apply, map_sum, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, evalFirstOrder_restrictSlice, evalFirstOrder_def]
  simp

end Restrict

/-! ### Invariant extensions -/

section Extend

variable {ι ν K 𝔤 : Type*} [Field K] [LieRing 𝔤] [LieAlgebra K 𝔤]
  {S T : Type*} [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]

section Projection

variable (W : Submodule K 𝔤) (f : 𝔤)

/-- The projection of the connections onto `d + (f + W((t))) dt`, for a submodule `W` of `𝔤`, along
a complement of `W`. -/
private def projSlice (a : S⸨X⸩ ⊗[K] 𝔤) : S⸨X⸩ ⊗[K] 𝔤 :=
  1 ⊗ₜ f + (W.projection _ W.exists_isCompl.choose_spec).baseChange S⸨X⸩ (a - 1 ⊗ₜ f)

private theorem projSlice_sub_mem (a : S⸨X⸩ ⊗[K] 𝔤) :
    projSlice W f a - 1 ⊗ₜ f ∈ W.baseChange S⸨X⸩ := by
  rw [projSlice, add_sub_cancel_left]
  induction a - 1 ⊗ₜ f using TensorProduct.inductionOn with
  | add u v hu hv => rw [map_add]; exact add_mem hu hv
  | tmul s x =>
    exact Submodule.tmul_mem_baseChange_of_mem _ (W.projection_apply_mem _ x)

variable {W f} in
private theorem projSlice_eq_self {a : S⸨X⸩ ⊗[K] 𝔤} (ha : a - 1 ⊗ₜ f ∈ W.baseChange S⸨X⸩) :
    projSlice W f a = a := by
  have h : W.baseChange S⸨X⸩ ≤ LinearMap.eqLocus
      ((W.projection _ W.exists_isCompl.choose_spec).baseChange S⸨X⸩) LinearMap.id :=
    Submodule.baseChange_le_iff_le_comap.2 fun x hx ↦ by
      simpa using congrArg _ (W.projection_apply_left _ ⟨x, hx⟩)
  rw [projSlice, LinearMap.mem_eqLocus.1 (h ha), LinearMap.id_apply, add_sub_cancel]

private theorem map_projSlice (F : S →ₐ[K] T) (a : S⸨X⸩ ⊗[K] 𝔤) :
    ExtendScalars.map (HahnSeries.mapAlgHom F) LieHom.id (projSlice W f a) =
      projSlice W f (ExtendScalars.map (HahnSeries.mapAlgHom F) LieHom.id a) := by
  -- A change of coefficients commutes with the extension of a linear map.
  have h (P : 𝔤 →ₗ[K] 𝔤) (x : S⸨X⸩ ⊗[K] 𝔤) :
      ExtendScalars.map (HahnSeries.mapAlgHom F) LieHom.id (P.baseChange S⸨X⸩ x) =
        P.baseChange T⸨X⸩ (ExtendScalars.map (HahnSeries.mapAlgHom F) LieHom.id x) := by
    simp only [ExtendScalars.map_lieHomId_eq_rTensor, LinearMap.rTensor_baseChange]
  simp [projSlice, h]

end Projection

variable {c : Basis ι K 𝔤} {κ : LinearMap.BilinForm K 𝔤} (hκb : Function.Bijective κ)

variable [CharZero K] [FiniteDimensional K 𝔤] {h e f : 𝔤} (t : IsSl2Triple h e f) [Fintype ν]
  (p : Basis ν K (ad K 𝔤 e).ker)

variable (c) in
/-- **The invariant extension of functions on the slice.** Let `(h, e, f)` be an `sl₂` triple
in `𝔤` and `p` a basis of `ker (ad e)`. The invariant extension of a function `u` of the
Drinfeld–Sokolov coordinates is the function on connections whose value at `d + a dt`, where `a - f`
has nonnegative weight for `ad h`, is the value of `u` at the Drinfeld–Sokolov coordinates of
`d + a dt` (`TauCeti.CurrentAlgebra.evalConnection_extendSlice`). It is extended to all connections
by composing with a linear projection of `𝔤` onto the part of nonnegative weight. -/
def extendSlice : LaurentCoordinateAlgebra ν K →ₐ[K] LaurentCoordinateAlgebra ι K :=
  pullback (fun N ↦ t.normalFormCoordinates (relativeLaurentSeriesDerivation K _) p
      (projSlice ((LieFiltration.ofEigenspaceAd K h).layer 0) f (genericConnection c hκb N)))
    (fun _ ↦ exists_isPoleBound _) fun N j ↦ by
      rw [← HahnSeries.mapAlgHom_apply, ← congrFun (t.normalFormCoordinates_map p _
          (relativeLaurentSeriesDerivation_mapAlgHom _) (projSlice_sub_mem _ _ _)) j,
        map_projSlice, map_genericConnection hκb _ (A := genericConnection c hκb N)]
      simp [connectionCoordinates_genericConnection]

variable (c) in
/-- The invariant extension is continuous. -/
theorem continuous_extendSlice : Continuous (extendSlice c hκb t p) :=
  continuous_pullback _ _ _

/-- **The values of the invariant extension**: at a connection `d + a dt` over a commutative
`K`-algebra `S`, where `a - f` has nonnegative weight, it is the value of `u` at the
Drinfeld–Sokolov coordinates. -/
theorem evalConnection_extendSlice {a : S⸨X⸩ ⊗[K] 𝔤}
    (ha : a - 1 ⊗ₜ f ∈ ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange S⸨X⸩)
    (u : LaurentCoordinateAlgebra ν K) :
    evalConnection c κ a (extendSlice c hκb t p u) =
      eval (t.normalFormCoordinates (relativeLaurentSeriesDerivation K S) p a)
        (exists_isPoleBound _) u := by
  obtain ⟨N, hN⟩ := exists_isPoleBound_connectionCoordinates c κ a
  rw [evalConnection_eq_eval c κ rfl ⟨N, hN⟩, extendSlice, eval_pullback _ _ _ _ hN]
  simp only [← HahnSeries.mapAlgHom_apply, ← congrFun (t.normalFormCoordinates_map p _
      (relativeLaurentSeriesDerivation_mapAlgHom _) (projSlice_sub_mem _ _ _)) _, map_projSlice,
    map_genericConnection hκb _ (map_stageEval_genericTuple hN), projSlice_eq_self ha]

/-- The restriction to the slice of the invariant extension of a function is the function. -/
@[simp]
theorem restrictSlice_extendSlice (u : LaurentCoordinateAlgebra ν K) :
    restrictSlice c κ f (fun j ↦ (p j : 𝔤)) (extendSlice c hκb t p u) = u := by
  refine ext_of_forall_eval_eq fun q hq ↦ ?_
  rw [eval_restrictSlice, evalConnection_extendSlice hκb t p (t.sliceConnection_sub_mem_layer_zero
    (fun j ↦ (p j).property) q)]
  simp only [t.normalFormCoordinates_sliceConnection]

end Extend

/-! ### The reduced algebra -/

section DrinfeldSokolov

variable {ι ν K 𝔤 : Type*} [Field K] [CharZero K] [LieRing 𝔤] [LieAlgebra K 𝔤]
  [FiniteDimensional K 𝔤] [IsKilling K 𝔤] {H : LieSubalgebra K 𝔤} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H 𝔤] {b : (rootSystem H).Base} (c : Basis ι K 𝔤)
  {κ : LinearMap.BilinForm K 𝔤} (hκ : κ.lieInvariant 𝔤) (hκs : κ.IsSymm)
  (hκb : Function.Bijective κ) {e f : 𝔤}
  (t : IsSl2Triple ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤) e f)
  [Fintype ν] (p : Basis ν K (ad K 𝔤 e).ker)

/-- **Invariant extensions lie in the normalizer** of the ideal of the level set, so they define
classes in the Drinfeld–Sokolov reduced algebra. -/
theorem extendSlice_mem_normalizer (u : LaurentCoordinateAlgebra ν K) :
    extendSlice c hκb t p u ∈ (affinePoisson c hκ hκs).normalizer
      (levelIdeal c κ (positiveNilradical H b) (1 ⊗ₜ f)) := by
  refine (mem_normalizer_levelIdeal_iff_forall_evalFirstOrder c hκb hκ hκs).2 fun A hA x hx ↦ ?_
  rw [mem_levelSet_iff_sub_mem_layer_zero b hκ hκb.injective] at hA
  -- Over an algebra with a square-zero element, the first-order variation is a gauge transform.
  have key {R : Type _} [CommRing R] [Algebra K R] (F : DualNumber K →ₐ[K] R) :
      F (evalFirstOrder c κ A (vectorFieldDerivation K 𝔤 1 x + ⁅A, x⁆) (extendSlice c hκb t p u)) =
        algebraMap K R (evalConnection c κ A (extendSlice c hκb t p u)) := by
    have hr : F DualNumber.eps ^ 2 = 0 := by
      rw [← map_pow, DualNumber.eps_pow_two, map_zero]
    have hx' : vectorFieldDerivation K 𝔤 1 x + ⁅A, x⁆ =
        ⁅-x, A⁆ - vectorFieldDerivation K 𝔤 1 (-x) := by
      rw [map_neg, neg_lie, lie_skew, sub_neg_eq_add, add_comm]
    have hiA := ExtendScalars.map_sub_one_tmul_mem_baseChange
      (HahnSeries.mapAlgHom (Algebra.ofId K R) : K⸨X⸩ →ₐ[K] R⸨X⸩) hA
    have hix : (HahnSeries.single 0 (F DualNumber.eps) : R⸨X⸩) •
        ExtendScalars.map (HahnSeries.mapAlgHom (Algebra.ofId K R)) LieHom.id (-x) ∈
          ((LieFiltration.ofEigenspaceAd K
            ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤)).layer 2).baseChange R⸨X⸩ := by
      rw [ofEigenspaceAd_twoWeylVector_flip_layer_two_eq_positiveNilradical]
      exact Submodule.smul_mem _ _ (ExtendScalars.map_mem_baseChange _ (f := LieHom.id) le_rfl
        (LieSubalgebra.mem_baseChange_iff.1 (neg_mem hx)))
    rw [← AlgHom.comp_apply, ← evalConnection_map_add_smul_map, hx',
      ← expGauge_single_smul_map_of_sq_eq_zero _ _ hr, evalConnection_extendSlice hκb t p,
      evalConnection_extendSlice hκb t p hA]
    · simp only [t.normalFormCoordinates_expGauge _ p hix, t.normalFormCoordinates_map p _
        (relativeLaurentSeriesDerivation_mapAlgHom (Algebra.ofId K R)) hA,
        HahnSeries.mapAlgHom_apply]
      exact AlgHom.congr_fun (eval_map _ (Algebra.ofId K R)) u
    · exact (expGauge_sub_mem_baseChange_layer_zero_iff zero_le_two
        t.f_mem_ofEigenspaceAd_layer_neg_two _ hix).2 hiA
  simpa only [AlgHom.id_apply, TrivSqZeroExt.algebraMap_eq_inl] using key (AlgHom.id K _)

/-- **Invariant functions and normal forms**: at a connection in the level set, a function in the
normalizer of the ideal of the level set has the same value as at the Drinfeld–Sokolov normal form
of the connection. -/
theorem evalConnection_normalForm_of_mem_normalizer {g : LaurentCoordinateAlgebra ι K}
    (hg : g ∈ (affinePoisson c hκ hκs).normalizer
      (levelIdeal c κ (positiveNilradical H b) (1 ⊗ₜ f))) {A : currentAlgebra K 𝔤}
    (hA : A ∈ levelSet κ (positiveNilradical H b) (1 ⊗ₜ f)) :
    evalConnection c κ (t.normalForm (relativeLaurentSeriesDerivation K K) A) g =
      evalConnection c κ A g := by
  rw [t.normalForm_def, ← vectorFieldDerivation_one]
  exact evalConnection_expGauge_of_mem_normalizer c hκ hκs
    (isCoisotropic_levelIdeal_positiveNilradical b c hκ hκs t.f_mem_ofEigenspaceAd_layer_neg_two)
    hg hA (LieSubalgebra.mem_baseChange_iff.2
      (normalFormGauge_mem_positiveNilradical b t (relativeLaurentSeriesDerivation K K) A))

include hκ in
/-- Functions in the ideal of the level set restrict to zero on every slice in the direction of the
Borel subalgebra. -/
theorem restrictSlice_eq_zero_of_mem_levelIdeal {f : 𝔤} {p : ν → 𝔤}
    (hp : ∀ j, p j ∈ (LieFiltration.ofEigenspaceAd K
      ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤)).layer 0)
    {g : LaurentCoordinateAlgebra ι K}
    (hg : g ∈ levelIdeal c κ (positiveNilradical H b) (1 ⊗ₜ f)) : restrictSlice c κ f p g = 0 := by
  refine ext_of_forall_eval_eq fun q hq ↦ ?_
  rw [eval_restrictSlice, map_zero]
  refine evalConnection_eq_zero_of_mem_levelIdeal c (mem_levelSet_iff.2 fun x hx ↦ ?_) hg
  rw [LieSubalgebra.mem_baseChange_iff,
    ← ofEigenspaceAd_twoWeylVector_flip_layer_two_eq_positiveNilradical] at hx
  rw [residueProductPairing_apply_eq_coeff_baseChange,
    hκ.baseChange_apply_eq_zero_of_mem_ofEigenspaceAd_layer (i := 0) (by norm_num) ?_ hx,
    HahnSeries.coeff_zero]
  exact sliceConnection_sub_mem_baseChange f hp q

include t hκb in
/-- **Invariant functions are determined by their restriction to the slice**: a function in the
normalizer of the ideal of the level set vanishes on the slice exactly when it lies in the ideal. -/
theorem restrictSlice_eq_zero_iff {g : LaurentCoordinateAlgebra ι K}
    (hg : g ∈ (affinePoisson c hκ hκs).normalizer
      (levelIdeal c κ (positiveNilradical H b) (1 ⊗ₜ f))) :
    restrictSlice c κ f (fun j ↦ (p j : 𝔤)) g = 0 ↔
      g ∈ levelIdeal c κ (positiveNilradical H b) (1 ⊗ₜ f) := by
  refine ⟨fun h ↦ ?_, restrictSlice_eq_zero_of_mem_levelIdeal c hκ fun j ↦
    t.ker_ad_e_le_layer_zero (p j).property⟩
  · refine (mem_levelIdeal_iff_forall_evalConnection_eq_zero c hκb).2 fun A hA ↦ ?_
    have hA' := (mem_levelSet_iff_sub_mem_layer_zero b hκ hκb.injective).1 hA
    -- The value at `A` is the value at the normal form of `A`, which lies in the slice.
    rw [← evalConnection_normalForm_of_mem_normalizer c hκ hκs t hg hA,
      ← t.sliceConnection_normalFormCoordinates _ p hA',
      ← eval_restrictSlice c κ f _ _ (exists_isPoleBound _), h, map_zero]

/-- The invariant extension of the restriction to the slice of a function in the normalizer agrees
with the function modulo the ideal of the level set. -/
theorem extendSlice_restrictSlice_sub_mem_levelIdeal {g : LaurentCoordinateAlgebra ι K}
    (hg : g ∈ (affinePoisson c hκ hκs).normalizer
      (levelIdeal c κ (positiveNilradical H b) (1 ⊗ₜ f))) :
    extendSlice c hκb t p (restrictSlice c κ f (fun j ↦ (p j : 𝔤)) g) - g ∈
      levelIdeal c κ (positiveNilradical H b) (1 ⊗ₜ f) := by
  rw [← restrictSlice_eq_zero_iff c hκ hκs hκb t p
      (sub_mem (extendSlice_mem_normalizer c hκ hκs hκb t p _) hg),
    map_sub, restrictSlice_extendSlice, sub_self]

/-- Restriction of invariant functions to the slice, as a homomorphism on the reduced algebra. -/
private def reducedToSlice :
    DrinfeldSokolovAlgebra b c hκ hκs f →A[K] LaurentCoordinateAlgebra ν K :=
  Ideal.Quotient.liftA _
    ⟨(restrictSlice c κ f fun j ↦ (p j : 𝔤)).comp (Subalgebra.val _),
      (continuous_restrictSlice c κ f _).comp continuous_subtypeVal⟩ fun g hg ↦
    (restrictSlice_eq_zero_iff c hκ hκs hκb t p g.property).2
      ((affinePoisson c hκ hκs).mem_under_normalizer_iff.1 hg)

/-- The class of the invariant extension of a function on the slice. -/
private def sliceToReduced :
    LaurentCoordinateAlgebra ν K →A[K] DrinfeldSokolovAlgebra b c hκ hκs f :=
  (Ideal.Quotient.mkA K _).comp
    ⟨(extendSlice c hκb t p).codRestrict _ (extendSlice_mem_normalizer c hκ hκs hκb t p),
      (continuous_extendSlice c hκb t p).subtype_mk _⟩

private theorem reducedToSlice_mk (g : (affinePoisson c hκ hκs).normalizer
      (levelIdeal c κ (positiveNilradical H b) (1 ⊗ₜ f))) :
    reducedToSlice c hκ hκs hκb t p (Ideal.Quotient.mk _ g) =
      restrictSlice c κ f (fun j ↦ (p j : 𝔤)) g :=
  Ideal.Quotient.liftA_mk _ _ _ g

private theorem sliceToReduced_apply (u : LaurentCoordinateAlgebra ν K) :
    sliceToReduced c hκ hκs hκb t p u =
      Ideal.Quotient.mk _
        ⟨extendSlice c hκb t p u, extendSlice_mem_normalizer c hκ hκs hκb t p u⟩ :=
  Ideal.Quotient.mkA_apply _ _ _

/-- **The Drinfeld–Sokolov reduction is the algebra of functions on opers.** Restriction of
functions to the slice `d + (f + ∑ j, q j ⊗ p j) dt`, for a basis `p` of `ker (ad e)`, is an
isomorphism of topological algebras from the Drinfeld–Sokolov reduced algebra to the algebra of
functions of the Drinfeld–Sokolov coordinates `q`. Its inverse sends a function to the class of its
invariant extension. -/
def drinfeldSokolovEquiv :
    DrinfeldSokolovAlgebra b c hκ hκs f ≃A[K] LaurentCoordinateAlgebra ν K where
  toFun := reducedToSlice c hκ hκs hκb t p
  invFun := sliceToReduced c hκ hκs hκb t p
  left_inv x := by
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [reducedToSlice_mk, sliceToReduced_apply, Ideal.Quotient.eq,
      PoissonBracket.mem_under_normalizer_iff, AddSubgroupClass.coe_sub]
    exact extendSlice_restrictSlice_sub_mem_levelIdeal c hκ hκs hκb t p g.property
  right_inv u := by
    rw [sliceToReduced_apply, reducedToSlice_mk, restrictSlice_extendSlice]
  map_mul' := map_mul _
  map_add' := map_add _
  map_smul' := map_smul _
  continuous_toFun := (reducedToSlice c hκ hκs hκb t p).continuous
  continuous_invFun := (sliceToReduced c hκ hκs hκb t p).continuous

/-- The isomorphism sends the class of an invariant function to its restriction to the slice. -/
@[simp]
theorem drinfeldSokolovEquiv_mk (g : (affinePoisson c hκ hκs).normalizer
      (levelIdeal c κ (positiveNilradical H b) (1 ⊗ₜ f))) :
    drinfeldSokolovEquiv c hκ hκs hκb t p (Ideal.Quotient.mk _ g) =
      restrictSlice c κ f (fun j ↦ (p j : 𝔤)) g :=
  Ideal.Quotient.liftA_mk _ _ _ g

/-- The inverse isomorphism sends a function to the class of its invariant extension. -/
@[simp]
theorem drinfeldSokolovEquiv_symm_apply (u : LaurentCoordinateAlgebra ν K) :
    (drinfeldSokolovEquiv c hκ hκs hκb t p).symm u =
      Ideal.Quotient.mk _
        ⟨extendSlice c hκb t p u, extendSlice_mem_normalizer c hκ hκs hκb t p u⟩ :=
  sliceToReduced_apply c hκ hκs hκb t p u

/-- **The values of the isomorphism**: the value of a class at a connection `d + A dt` in the level
set is the value of the corresponding function at the Drinfeld–Sokolov coordinates of `d + A dt`. -/
theorem eval_drinfeldSokolovEquiv {A : currentAlgebra K 𝔤}
    (hA : A ∈ levelSet κ (positiveNilradical H b) (1 ⊗ₜ f))
    (x : DrinfeldSokolovAlgebra b c hκ hκs f) :
    eval (t.normalFormCoordinates (relativeLaurentSeriesDerivation K K) p A) (exists_isPoleBound _)
        (drinfeldSokolovEquiv c hκ hκs hκb t p x) = evalReduced c hκ hκs hA x := by
  obtain ⟨u, rfl⟩ := (drinfeldSokolovEquiv c hκ hκs hκb t p).symm.surjective x
  rw [ContinuousAlgEquiv.apply_symm_apply, drinfeldSokolovEquiv_symm_apply, evalReduced_mk,
    evalConnection_extendSlice hκb t p
      ((mem_levelSet_iff_sub_mem_layer_zero b hκ hκb.injective).1 hA)]

/-- **The Drinfeld–Sokolov bracket on functions on opers**: the Poisson bracket on the functions of
the Drinfeld–Sokolov coordinates which corresponds to the reduced bracket
`TauCeti.CurrentAlgebra.drinfeldSokolovPoisson` under the isomorphism
`TauCeti.CurrentAlgebra.drinfeldSokolovEquiv`. -/
def drinfeldSokolovOperPoisson : PoissonBracket K (LaurentCoordinateAlgebra ν K) :=
  PoissonBracket.congr (drinfeldSokolovEquiv c hκ hκs hκb t p).toAlgEquiv
    (drinfeldSokolovPoisson b c hκ hκs f)

/-- The isomorphism of the reduced algebra with the functions on opers is a Poisson isomorphism. -/
theorem isPoissonHom_drinfeldSokolovEquiv :
    PoissonBracket.IsPoissonHom (drinfeldSokolovPoisson b c hκ hκs f)
      (drinfeldSokolovOperPoisson c hκ hκs hκb t p)
      (drinfeldSokolovEquiv c hκ hκs hκb t p).toAlgEquiv :=
  PoissonBracket.isPoissonHom_congr _ _

/-- **The bracket of restrictions of invariant functions** is the restriction of their affine
Poisson bracket. -/
theorem drinfeldSokolovOperPoisson_restrictSlice {g₁ g₂ : LaurentCoordinateAlgebra ι K}
    (hg₁ : g₁ ∈ (affinePoisson c hκ hκs).normalizer
      (levelIdeal c κ (positiveNilradical H b) (1 ⊗ₜ f)))
    (hg₂ : g₂ ∈ (affinePoisson c hκ hκs).normalizer
      (levelIdeal c κ (positiveNilradical H b) (1 ⊗ₜ f))) :
    drinfeldSokolovOperPoisson c hκ hκs hκb t p (restrictSlice c κ f (fun j ↦ (p j : 𝔤)) g₁)
        (restrictSlice c κ f (fun j ↦ (p j : 𝔤)) g₂) =
      restrictSlice c κ f (fun j ↦ (p j : 𝔤)) (affinePoisson c hκ hκs g₁ g₂) := by
  have h := isPoissonHom_drinfeldSokolovEquiv c hκ hκs hκb t p |>.map_apply
    (Ideal.Quotient.mk _ ⟨g₁, hg₁⟩) (Ideal.Quotient.mk _ ⟨g₂, hg₂⟩)
  rw [PoissonBracket.reduction_mk_mk] at h
  simpa using h.symm

/-- **The Drinfeld–Sokolov bracket in terms of invariant extensions**: extend the two functions,
take the affine Poisson bracket, and restrict to the slice. -/
theorem drinfeldSokolovOperPoisson_apply (u₁ u₂ : LaurentCoordinateAlgebra ν K) :
    drinfeldSokolovOperPoisson c hκ hκs hκb t p u₁ u₂ = restrictSlice c κ f (fun j ↦ (p j : 𝔤))
      (affinePoisson c hκ hκs (extendSlice c hκb t p u₁) (extendSlice c hκb t p u₂)) := by
  rw [← drinfeldSokolovOperPoisson_restrictSlice c hκ hκs hκb t p
    (extendSlice_mem_normalizer c hκ hκs hκb t p u₁)
    (extendSlice_mem_normalizer c hκ hκs hκb t p u₂), restrictSlice_extendSlice,
    restrictSlice_extendSlice]

/-- The Drinfeld–Sokolov bracket is the only Poisson bracket for which the bracket of the
restrictions of two invariant functions is the restriction of their affine Poisson bracket. -/
theorem eq_drinfeldSokolovOperPoisson {π : PoissonBracket K (LaurentCoordinateAlgebra ν K)}
    (hπ : ∀ g₁ ∈ (affinePoisson c hκ hκs).normalizer
        (levelIdeal c κ (positiveNilradical H b) (1 ⊗ₜ f)),
      ∀ g₂ ∈ (affinePoisson c hκ hκs).normalizer
        (levelIdeal c κ (positiveNilradical H b) (1 ⊗ₜ f)),
      π (restrictSlice c κ f (fun j ↦ (p j : 𝔤)) g₁) (restrictSlice c κ f (fun j ↦ (p j : 𝔤)) g₂) =
        restrictSlice c κ f (fun j ↦ (p j : 𝔤)) (affinePoisson c hκ hκs g₁ g₂)) :
    π = drinfeldSokolovOperPoisson c hκ hκs hκb t p := by
  refine PoissonBracket.ext fun u₁ u₂ ↦ ?_
  rw [drinfeldSokolovOperPoisson_apply, ← hπ _ (extendSlice_mem_normalizer c hκ hκs hκb t p u₁) _
    (extendSlice_mem_normalizer c hκ hκs hκb t p u₂), restrictSlice_extendSlice,
    restrictSlice_extendSlice]

/-- The Drinfeld–Sokolov bracket is jointly continuous. -/
theorem continuous_drinfeldSokolovOperPoisson :
    Continuous fun u : LaurentCoordinateAlgebra ν K × LaurentCoordinateAlgebra ν K ↦
      drinfeldSokolovOperPoisson c hκ hκs hκb t p u.1 u.2 := by
  simp only [drinfeldSokolovOperPoisson_apply]
  exact (continuous_restrictSlice c κ f _).comp ((continuous_affinePoisson c hκ hκs).comp
    (((continuous_extendSlice c hκb t p).comp continuous_fst).prodMk
      ((continuous_extendSlice c hκb t p).comp continuous_snd)))

end DrinfeldSokolov

end TauCeti.CurrentAlgebra
