/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Oper.Regular.Locus
public import TauCeti.Algebra.Lie.Current.EnergyMomentum
public import TauCeti.Algebra.Lie.Current.HamiltonianReduction.DrinfeldSokolov
public import TauCeti.Algebra.Lie.Killing.Basic
public import TauCeti.Algebra.Lie.Killing.InvariantForm
public import TauCeti.Algebra.Lie.Oper.Slice
import Mathlib.Algebra.CharZero.Infinite
import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Oper.VectorField
import TauCeti.Algebra.Lie.Sl2.Exponents
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension.Submodule

/-!
# The energy–momentum series and the Drinfeld–Sokolov bracket

Let `𝔤` be a split semisimple Lie algebra over a field `K` of characteristic zero with a principal
`sl₂` triple `(2ρ^∨, e, f)` and a nondegenerate invariant form `κ`, which is symmetric by
`LinearMap.BilinForm.lieInvariant.isSymm_of_isKilling`. The functions of the Drinfeld–Sokolov
coordinates `q` of the connections `d + (f + ∑ l, q_l(t) ⊗ p_l) dt`, for a basis `p` of
`ker (ad e)`, carry the Drinfeld–Sokolov bracket
`TauCeti.CurrentAlgebra.drinfeldSokolovOperPoisson`. This file computes the Hamiltonian vector
fields of the functions of the energy–momentum series

`T = (1/2) κ(A, A) + (κ(A, ρ^∨))'`,

which on the slice is the linear combination `T = ∑ l, κ(f, p_l) q_l` of the coordinates
(`TauCeti.CurrentAlgebra.energyMomentum_sliceConnection`), and deduces the bracket in rank one.

* For a function `u` of one Laurent series with gradient `a` at `T`, the derivation `{u ∘ T, ·}` is
  the infinitesimal change of the coordinates `q` under the vector field `a(t) ∂_t`
  (`TauCeti.CurrentAlgebra.evalFirstOrder_eq_of_eq_operLieDeriv`). So the bracket contains the
  infinitesimal action of the changes of the coordinate `t` on opers.
* In particular the series `T` changes by `a T' + 2 a' T - (1/2) κ(f, e) a'''`
  (`TauCeti.CurrentAlgebra.eval_drinfeldSokolovOperPoisson_operEnergyMomentumHom_coord`): the
  coefficients of `T` generate a Virasoro Poisson algebra, with central charge proportional to
  `κ(f, e)`. If `κ(f, e) ≠ 0`, then `κ(f, e)⁻¹ T` transforms like the coordinate of a `PGL₂`-oper,
  and it is a Poisson map to the opers of `PGL₂` with `κ(f, e)⁻¹` times the bracket
  `TauCeti.ProjectiveGeneralLinear.completedOperPoisson`
  (`TauCeti.CurrentAlgebra.isPoissonHom_operEnergyMomentumHom_comp_scaleEquiv`). The condition
  `κ(f, e) ≠ 0` does not follow from nondegeneracy of `κ`: it fails for `sl₂ × sl₂` and the
  difference of the two Killing forms.
* If `ker (ad e)` is spanned by `e`, then `κ(f, e) ≠ 0`. For the basis `p () = e` of `ker (ad e)`,
  that is, for the coordinate `q` of the connections `d + (f + q(t) ⊗ e) dt`, the series is
  `T = κ(f, e) q`, and the Drinfeld–Sokolov bracket is `κ(f, e)⁻¹` times the bracket
  `completedOperPoisson`, which is defined by an explicit formula
  (`TauCeti.CurrentAlgebra.drinfeldSokolovOperPoisson_eq_smul_completedOperPoisson`). If moreover
  `κ(2ρ^∨, 2ρ^∨) = 2`, as for the trace form of `sl₂`, the two brackets are equal
  (`TauCeti.CurrentAlgebra.drinfeldSokolovOperPoisson_eq_completedOperPoisson`).

**Proof.** By `TauCeti.CurrentAlgebra.evalFirstOrder_gradedLieDeriv_sub`, the Hamiltonian vector
field of `u ∘ T` for the affine Poisson bracket is `a A' + a' (A + [ρ^∨, A]) - a'' ρ^∨` at `A`. At a
connection in the level set `d + (f + 𝔟((t))) dt` it is tangent to the level set, so `u ∘ T` is an
invariant function. On the slice, adding the covariant derivative of `-(1/2) a'' e`, under which
invariant functions do not change, turns the vector field into the infinitesimal change of the
canonical representative (`IsSl2Triple.operLieDeriv_eq_gradedLieDeriv_sub_add`).

## Main definitions

* `TauCeti.CurrentAlgebra.operEnergyMomentumHom`: the substitution of `∑ l, κ(f, p_l) q_l` in
  functions of one Laurent series.

## Main results

* `TauCeti.CurrentAlgebra.energyMomentumHom_mem_normalizer` and
  `TauCeti.CurrentAlgebra.restrictSlice_energyMomentumHom`: the functions of the energy–momentum
  series are gauge invariant on the level set, and their restrictions to the slice.
* The theorems named in the list at the start.

## References

* V. G. Drinfeld and V. V. Sokolov, *Lie algebras and equations of Korteweg–de Vries type*,
  J. Soviet Math. **30** (1985), 1975–2036.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. **103** (2007),
  §4.2.3, §4.2.4 and §8.3.2.
-/

public section

noncomputable section

open Module TrivSqZeroExt
open scoped TensorProduct LaurentSeries

namespace TauCeti.CurrentAlgebra

open LaurentCoordinateAlgebra _root_.LieAlgebra _root_.LieAlgebra.IsKilling

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra

/-! ### The energy–momentum series in the slice -/

section OperEnergyMomentum

variable {ν K 𝔤 S : Type*} [CommRing K] [AddCommGroup 𝔤] [Module K 𝔤] [Fintype ν] [CommRing S]
  [Algebra K S] (κ : LinearMap.BilinForm K 𝔤) (f : 𝔤) (p : ν → 𝔤)

/-- **The functions of the energy–momentum series in the slice.** For the coordinates `q` of the
slice `d + (f + ∑ l, q l ⊗ p l) dt`, this is the substitution `u ↦ u(∑ l, κ(f, p l) q l)` of
functions of one Laurent series (`TauCeti.CurrentAlgebra.eval_operEnergyMomentumHom`). For the
Drinfeld–Sokolov slice the argument is the energy–momentum series
(`TauCeti.CurrentAlgebra.energyMomentum_sliceConnection`). -/
def operEnergyMomentumHom : LaurentCoordinateAlgebra Unit K →ₐ[K] LaurentCoordinateAlgebra ν K :=
  pullback (fun N _ ↦ ∑ l, κ f (p l) • genericTuple ν K N l) (fun _ ↦ exists_isPoleBound _)
    fun N _ ↦ by
      -- Linear combinations are preserved because `HahnSeries.map` is the homomorphism `mapAlgHom`.
      simp only [← HahnSeries.mapAlgHom_apply, map_sum, map_smul]
      simp only [HahnSeries.mapAlgHom_apply, map_stageRestrict_genericTuple]

/-- The substitution of the energy–momentum series is continuous. -/
theorem continuous_operEnergyMomentumHom : Continuous (operEnergyMomentumHom κ f p) :=
  continuous_pullback _ _ _

/-- The image of the coordinate `q_j` is `∑ l, κ(f, p l) q_(l,j)`. -/
@[simp]
theorem operEnergyMomentumHom_coord (j : ℤ) :
    operEnergyMomentumHom κ f p (coord () j) = ∑ l, κ f (p l) • coord l j := by
  ext N : 1
  rw [operEnergyMomentumHom, proj_pullback, eval_coord]
  simp [MvPolynomial.smul_eq_C_mul]

/-- The values of the substitution of the energy–momentum series. -/
@[simp]
theorem eval_operEnergyMomentumHom (q : ν → S⸨X⸩) (u : LaurentCoordinateAlgebra Unit K) :
    eval q (exists_isPoleBound _) (operEnergyMomentumHom κ f p u) =
      eval (fun _ ↦ ∑ l, κ f (p l) • q l) (exists_isPoleBound _) u :=
  eval_apply_eq_eval _ _ (continuous_operEnergyMomentumHom κ f p) (fun ⟨⟩ j ↦ by simp) u

/-- The value of `u(∑ l, κ(f, p l) q l)` at the first-order deformation `q + ε q'` is the value of
`u` at the first-order deformation `∑ l, κ(f, p l) (q l + ε q' l)`. -/
@[simp]
theorem evalFirstOrder_operEnergyMomentumHom (q q' : ν → S⸨X⸩)
    (u : LaurentCoordinateAlgebra Unit K) :
    LaurentCoordinateAlgebra.evalFirstOrder q q' (exists_isPoleBound _) (exists_isPoleBound _)
        (operEnergyMomentumHom κ f p u) =
      LaurentCoordinateAlgebra.evalFirstOrder (fun _ ↦ ∑ l, κ f (p l) • q l)
        (fun _ ↦ ∑ l, κ f (p l) • q' l) (exists_isPoleBound _) (exists_isPoleBound _) u :=
  evalFirstOrder_apply_eq_evalFirstOrder _ _ _ _ (continuous_operEnergyMomentumHom κ f p)
    (fun ⟨⟩ j ↦ by ext <;> simp [fst_sum, snd_sum]) u

end OperEnergyMomentum

/-! ### The energy–momentum series on the Drinfeld–Sokolov level set -/

section DrinfeldSokolov

-- A Lie algebra with nondegenerate Killing form is finite-dimensional; this supplies the
-- finiteness instance that the root-system API and the Drinfeld–Sokolov bracket take.
attribute [local instance] TauCeti.finite_of_isKilling

variable {ι ν K 𝔤 : Type*} [Field K] [CharZero K] [LieRing 𝔤] [LieAlgebra K 𝔤]
  [IsKilling K 𝔤] {H : LieSubalgebra K 𝔤} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H 𝔤] {b : (rootSystem H).Base} (c : Basis ι K 𝔤)
  {κ : LinearMap.BilinForm K 𝔤} (hκ : κ.lieInvariant 𝔤) (hκb : Function.Bijective κ)
  {e f : 𝔤}
  (t : IsSl2Triple ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤) e f) [Fintype ν]

section Family

variable (hf : ⁅((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤), f⁆ = -(2 • f))

include hf in
/-- **The functions of the energy–momentum series are gauge invariant**: for `ρ = ρ^∨` and an
element `f` with `[ρ, f] = -f`, the function `u ∘ T` lies in the normalizer of the ideal of the
level set `d + (f + 𝔟((t))) dt`. -/
theorem energyMomentumHom_mem_normalizer (u : LaurentCoordinateAlgebra Unit K) :
    energyMomentumHom c hκb
        ((2 : K)⁻¹ • ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤)) u ∈
      (affinePoisson c hκ hκ.isSymm_of_isKilling).normalizer
        (levelIdeal c κ (positiveNilradical H b) (1 ⊗ₜ f)) := by
  refine (mem_normalizer_levelIdeal_iff c hκ hκ.isSymm_of_isKilling).2 fun x hx ↦
    (mem_levelIdeal_iff_forall_evalConnection_eq_zero c hκb).2 fun A hA ↦ ?_
  rw [mem_levelSet_iff_sub_mem_layer_zero b hκ hκb.injective] at hA
  rw [← PoissonBracket.apply_skew, map_neg,
    evalConnection_affinePoisson_energyMomentumHom_hamiltonian, neg_eq_zero]
  set D := relativeLaurentSeriesDerivation K K
  set F := LieFiltration.ofEigenspaceAd K ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤)
  set ρ : 𝔤 := (2 : K)⁻¹ • ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤)
  set a := gradient (fun _ ↦ energyMomentum κ ρ A) (exists_isPoleBound _) u ()
  have hρ : ρ ∈ F.layer 0 := Submodule.smul_mem _ _ <|
    LieFiltration.eigenspace_ad_zero_le_ofEigenspaceAd_layer_zero _ (by simp)
  have hfρ : f ∈ (ad K 𝔤 ρ).eigenspace ((-1 : ℤ) : K) := by
    rw [Module.End.mem_eigenspace_iff, ad_apply, smul_lie, hf]
    push_cast
    module
  -- The variation of `A` has nonnegative weight, so it is tangent to the level set.
  have hv : gradedLieDeriv ρ D a A - D (D a) • 1 ⊗ₜ ρ ∈ (F.layer 0).baseChange K⸨X⸩ := by
    rw [← add_sub_cancel (1 ⊗ₜ f) A, gradedLieDeriv_one_tmul_add_of_mem hfρ]
    exact sub_mem (gradedLieDeriv_mem_baseChange
      (fun x hx ↦ by simpa only [add_zero] using F.lie_mem hρ hx) D a hA)
      (Submodule.smul_mem _ _ (Submodule.tmul_mem_baseChange_of_mem 1 hρ))
  have hmem := (mem_levelSet_iff_sub_mem_layer_zero b hκ hκb.injective (A₀ := 0)).2
    (by rwa [sub_zero])
  simpa using mem_levelSet_iff.1 hmem x hx

variable {p : ν → 𝔤} (hp : ∀ l, p l ∈ positiveNilradical H b)

include hκ hf hp in
/-- **The energy–momentum series on the slice**: for `ρ = ρ^∨`, an element `f` with `[ρ, f] = -f`
and a family `p` in `𝔫`, its value at the connection `d + (f + ∑ l, q l ⊗ p l) dt` is
`∑ l, κ(f, p l) q l`. For the Drinfeld–Sokolov slice the elements `p l` lie in `ker (ad e)`, which
is contained in `𝔫` (`IsSl2Triple.ker_ad_e_le_positiveNilradical`). -/
@[simp]
theorem energyMomentum_sliceConnection {S : Type*} [CommRing S] [Algebra K S] (q : ν → S⸨X⸩) :
    energyMomentum κ ((2 : K)⁻¹ • ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤))
        (sliceConnection f p q) =
      ∑ l, κ f (p l) • q l := by
  set ρ : 𝔤 := (2 : K)⁻¹ • ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤)
  -- The elements `p l` lie in `𝔫`, which is orthogonal to `𝔟`.
  have hpp (l m : ν) : κ (p l) (p m) = 0 :=
    hκ.apply_eq_zero_of_mem_positiveNilradical_of_mem_borelSubalgebra b (hp l)
      (positiveNilradical_le_borelSubalgebra H b (hp m))
  have hpρ (l : ν) : κ (p l) ρ = 0 :=
    hκ.apply_eq_zero_of_mem_positiveNilradical_of_mem_borelSubalgebra b (hp l)
      (le_borelSubalgebra H b ((2 : K)⁻¹ • twoWeylVector (rootSystem H).flip b.flip : H).property)
  have hff : κ f f = 0 := by
    simpa using hκ.apply_lie_of_lie_eq_smul (c := (-2 : K)) (v := f)
      (hf.trans (by module)) f
  set A : S⸨X⸩ ⊗[K] 𝔤 := sliceConnection f p q
  have hA : κ.baseChange S⸨X⸩ A A = (2 : K) • ∑ l, κ f (p l) • q l := by
    simp only [A, sliceConnection_def, (LinearMap.BilinForm.isSymm_baseChange S⸨X⸩
      hκ.isSymm_of_isKilling).apply_add_self]
    simp [LinearMap.BilinForm.baseChange_tmul, hpp, hff, LinearMap.sum_apply, ofNat_smul_eq_nsmul]
  have hAρ : κ.baseChange S⸨X⸩ A (1 ⊗ₜ ρ) = κ f ρ • 1 := by
    simp only [A, sliceConnection_def, map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply,
      LinearMap.BilinForm.baseChange_tmul, hpρ, zero_smul, Finset.sum_const_zero, add_zero,
      one_mul]
  simp only [energyMomentum_def, hA, hAρ, Derivation.map_smul, Derivation.map_one_eq_zero,
    smul_zero, add_zero, smul_smul, invOf_mul_self, one_smul]

include hκ hf hp in
/-- The restriction of `u ∘ T` to the slice `d + (f + ∑ l, q l ⊗ p l) dt`, for an element `f` with
`[ρ^∨, f] = -f` and a family `p` in `𝔫`. -/
@[simp]
theorem restrictSlice_energyMomentumHom (u : LaurentCoordinateAlgebra Unit K) :
    restrictSlice c κ f p (energyMomentumHom c hκb
        ((2 : K)⁻¹ • ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤)) u) =
      operEnergyMomentumHom κ f p u :=
  ext_of_forall_eval_eq fun q hq ↦ by
    simp only [eval_restrictSlice, evalConnection_energyMomentumHom, eval_operEnergyMomentumHom,
      energyMomentum_sliceConnection hκ hf hp]

end Family

variable (p : Basis ν K (ad K 𝔤 e).ker)

/-- **The energy–momentum series generates the changes of coordinate of opers.** Let `u` be a
function of one Laurent series, let `a` be its gradient at `T = ∑ l, κ(f, p l) q l`, and let `q'` be
the infinitesimal change `IsSl2Triple.operLieDeriv` of the Drinfeld–Sokolov coordinates `q` along
the vector field `a(t) ∂_t`. For the Drinfeld–Sokolov bracket the derivation `{u ∘ T, ·}` is at `q`
the derivative in the direction `q'`: `g(q + ε q') = g(q) + ε {u ∘ T, g}(q)`. -/
theorem evalFirstOrder_eq_of_eq_operLieDeriv
    (u : LaurentCoordinateAlgebra Unit K) (g : LaurentCoordinateAlgebra ν K) {q q' : ν → K⸨X⸩}
    (hq' : ∑ l, q' l ⊗ₜ[K] (p l : 𝔤) = t.operLieDeriv (relativeLaurentSeriesDerivation K K)
      (gradient (fun _ ↦ ∑ l, κ f (p l) • q l) (exists_isPoleBound _) u ())
      (∑ l, q l ⊗ₜ[K] (p l : 𝔤))) :
    LaurentCoordinateAlgebra.evalFirstOrder q q' (exists_isPoleBound _) (exists_isPoleBound _) g =
      inl (eval q (exists_isPoleBound _) g) +
        inr (eval q (exists_isPoleBound _) (drinfeldSokolovOperPoisson c hκ
          hκ.isSymm_of_isKilling hκb t p (operEnergyMomentumHom κ f (fun l ↦ (p l : 𝔤)) u) g)) := by
  set D := relativeLaurentSeriesDerivation K K
  have hκs := hκ.isSymm_of_isKilling
  set G := extendSlice c hκb t p g
  set A : currentAlgebra K 𝔤 := sliceConnection f (fun l ↦ (p l : 𝔤)) q
  have hG := extendSlice_mem_normalizer c hκ hκs hκb t p g
  have hA : A ∈ levelSet κ (positiveNilradical H b) (1 ⊗ₜ f) :=
    (mem_levelSet_iff_sub_mem_layer_zero b hκ hκb.injective).2
      (t.sliceConnection_sub_mem_layer_zero (fun j ↦ (p j).property) q)
  -- Both sides are values at the connection `A` of functions on the space of all connections.
  have hp (l : ν) : (p l : 𝔤) ∈ positiveNilradical H b :=
    t.ker_ad_e_le_positiveNilradical (p l).property
  rw [← restrictSlice_energyMomentumHom c hκ hκb t.lie_h_f_nsmul hp,
    ← restrictSlice_extendSlice (c := c) hκb t p g,
    drinfeldSokolovOperPoisson_restrictSlice c hκ hκs hκb t p
      (energyMomentumHom_mem_normalizer c hκ hκb t.lie_h_f_nsmul u) hG]
  simp only [evalFirstOrder_restrictSlice, eval_restrictSlice, hq',
    ← energyMomentum_sliceConnection hκ t.lie_h_f_nsmul hp]
  set ρ : 𝔤 := (2 : K)⁻¹ • ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤)
  set a := gradient (fun _ ↦ energyMomentum κ ρ A) (exists_isPoleBound _) u ()
  -- The covariant derivative of `x` brings the variation of `A` back to the slice.
  let x : currentAlgebra K 𝔤 := -((⅟2 : K⸨X⸩) * D (D a)) • 1 ⊗ₜ e
  have hx : x ∈ (positiveNilradical H b).baseChange K⸨X⸩ := by
    simpa only [x, TensorProduct.smul_tmul', smul_eq_mul, mul_one] using
      LieSubalgebra.tmul_mem_baseChange _ (t.ker_ad_e_le_positiveNilradical (by simp))
  have hv : t.operLieDeriv D a (∑ l, q l ⊗ₜ[K] (p l : 𝔤)) =
      (gradedLieDeriv ρ D a A - D (D a) • 1 ⊗ₜ ρ) +
        (vectorFieldDerivation K 𝔤 1 x + ⁅A, x⁆) := by
    simp only [vectorFieldDerivation_one, A, sliceConnection_def]
    exact t.operLieDeriv_eq_gradedLieDeriv_sub_add D a (sum_mem fun l _ ↦
      Submodule.tmul_mem_baseChange_of_mem (q l) (p l).property)
  -- The function `G` is invariant under the gauge transformation by `x`.
  have h0 : evalConnection c κ A (affinePoisson c hκ hκs (hamiltonian c x) G) = 0 :=
    evalConnection_eq_zero_of_mem_levelIdeal c hA
      ((mem_normalizer_levelIdeal_iff c hκ hκs).1 hG x hx)
  have h := evalFirstOrder_eq_of_derivation_hamiltonian c
    (D := affinePoisson c hκ hκs (energyMomentumHom c hκb ρ u + hamiltonian c x))
    ((continuous_affinePoisson c hκ hκs).comp (.prodMk_right _)) (A := A)
    (B := t.operLieDeriv D a (∑ l, q l ⊗ₜ[K] (p l : 𝔤))) (fun y ↦ by
      have h₁ := evalConnection_affinePoisson_energyMomentumHom_hamiltonian c hκ hκs hκb ρ A y u
      have h₂ := evalConnection_affinePoisson_hamiltonian_hamiltonian c hκ hκs A x y
      rw [hv, map_add _ (_ - _), LinearMap.add_apply, ← h₁, ← h₂]
      simp only [map_add, _root_.add_apply]) G
  have hG' : evalConnection c κ A (affinePoisson c hκ hκs
      (energyMomentumHom c hκb ρ u + hamiltonian c x) G) =
        evalConnection c κ A (affinePoisson c hκ hκs (energyMomentumHom c hκb ρ u) G) := by
    simp only [map_add, _root_.add_apply, h0, add_zero]
  rw [h, hG']

/-- **The Virasoro Poisson algebra in the functions on opers.** Let `T = ∑ l, κ(f, p l) q l`,
and let `a` be the gradient of `u` at `T`. For the Drinfeld–Sokolov bracket, the Hamiltonian vector
field of `u ∘ T` changes the series `T` by `a T' + 2 a' T - (1/2) κ(f, e) a'''`. -/
theorem eval_drinfeldSokolovOperPoisson_operEnergyMomentumHom_coord
    (u : LaurentCoordinateAlgebra Unit K) (q : ν → K⸨X⸩) (j : ℤ) :
    let T := ∑ l, κ f (p l) • q l
    let a := gradient (fun _ ↦ T) (exists_isPoleBound _) u ()
    let D := relativeLaurentSeriesDerivation K K
    eval q (exists_isPoleBound _) (drinfeldSokolovOperPoisson c hκ hκ.isSymm_of_isKilling hκb t p
        (operEnergyMomentumHom κ f (fun l ↦ (p l : 𝔤)) u)
        (operEnergyMomentumHom κ f (fun l ↦ (p l : 𝔤)) (coord () j))) =
      (a * D T + 2 * (D a * T) - κ f e • (⅟2 * D (D (D a)))).coeff j := by
  intro T a D
  have hT (r : ν → K⸨X⸩) : κ.baseChange K⸨X⸩ (1 ⊗ₜ f) (∑ l, r l ⊗ₜ (p l : 𝔤)) =
      ∑ l, κ f (p l) • r l := by simp [LinearMap.BilinForm.baseChange_tmul]
  obtain ⟨q', hq', -⟩ := Submodule.existsUnique_eq_sum_tmul_of_mem_baseChange p
    (t.operLieDeriv_mem_ker_ad_e D a (sum_mem fun l _ ↦
      Submodule.tmul_mem_baseChange_of_mem (q l) (p l).property))
  have h := congrArg snd (evalFirstOrder_eq_of_eq_operLieDeriv c hκ hκb t p u
    (operEnergyMomentumHom κ f (fun l ↦ (p l : 𝔤)) (coord () j)) hq'.symm)
  have hTq : T = κ.baseChange K⸨X⸩ (1 ⊗ₜ f) (∑ l, q l ⊗ₜ (p l : 𝔤)) := (hT q).symm
  rw [hTq, ← t.baseChange_one_tmul_f_operLieDeriv D hκ, hq', hT]
  simpa [mul_comm, snd_sum] using h.symm

/-- **The rescaled energy–momentum series is a Poisson map to the opers of `PGL₂`.** If
`m = κ(f, e)` is invertible, then substituting `m⁻¹ T` for the coordinate of a `PGL₂`-oper is a
Poisson homomorphism from `m⁻¹` times the bracket
`TauCeti.ProjectiveGeneralLinear.completedOperPoisson` to the Drinfeld–Sokolov bracket. -/
theorem isPoissonHom_operEnergyMomentumHom_comp_scaleEquiv {m : Kˣ} (hm : κ f e = m) :
    PoissonBracket.IsPoissonHom ((m⁻¹ : K) • ProjectiveGeneralLinear.completedOperPoisson K)
      (drinfeldSokolovOperPoisson c hκ hκ.isSymm_of_isKilling hκb t p)
      ((operEnergyMomentumHom κ f fun l ↦ (p l : 𝔤)).comp
        (scaleEquiv m⁻¹).toAlgEquiv.toAlgHom) := by
  refine PoissonBracket.isPoissonHom_of_dense_adjoin dense_adjoin_range_coord
    ((continuous_operEnergyMomentumHom ..).comp (scaleEquiv m⁻¹).continuous)
    (fun g ↦ (ProjectiveGeneralLinear.continuous_smul_completedOperPoisson K _).comp
      (.prodMk_right g))
    (fun g ↦ (continuous_drinfeldSokolovOperPoisson c hκ _ hκb t p).comp (.prodMk_right g)) ?_
  rintro _ ⟨⟨⟨⟩, i⟩, rfl⟩ _ ⟨⟨⟨⟩, j⟩, rfl⟩
  refine ext_of_forall_eval_eq fun q hq ↦ ?_
  set V := operEnergyMomentumHom κ f fun l ↦ (p l : 𝔤)
  set T := ∑ l, κ f (p l) • q l
  have hψ (x : LaurentCoordinateAlgebra Unit K) :
      eval q hq (V.comp (scaleEquiv m⁻¹).toAlgEquiv.toAlgHom x) =
        eval (fun _ ↦ (m⁻¹ : K) • T) (exists_isPoleBound _) x := by simp [V, T]
  have hc (n : ℤ) : V.comp (scaleEquiv m⁻¹).toAlgEquiv.toAlgHom (coord () n) =
      (m⁻¹ : K) • V (coord () n) := by
    have hs : (scaleEquiv m⁻¹).toAlgEquiv.toAlgHom (coord (k := K) () n) =
        (m⁻¹ : K) • coord () n := by simp
    rw [AlgHom.comp_apply, hs, map_smul]
  have h := eval_drinfeldSokolovOperPoisson_operEnergyMomentumHom_coord c hκ hκb t p
    (coord () i) q j
  have hD (a : K⸨X⸩) : ProjectiveGeneralLinear.operLieDeriv a ((m⁻¹ : K) • T) = (m⁻¹ : K) •
      (a * relativeLaurentSeriesDerivation K K T + 2 * (relativeLaurentSeriesDerivation K K a * T) -
        (m : K) • (⅟2 * relativeLaurentSeriesDerivation K K (relativeLaurentSeriesDerivation K K
          (relativeLaurentSeriesDerivation K K a)))) := by
    simp only [ProjectiveGeneralLinear.operLieDeriv_eq, laurentSeriesAlgebraDerivation_apply,
      relativeLaurentSeriesDerivation_apply, map_smul, mul_smul_comm, smul_sub, smul_add, smul_smul,
      inv_mul_cancel₀ m.ne_zero, one_smul]
  simp only [gradient_coord, Pi.single_eq_same, hm] at h
  simp only [hψ, hc, PoissonBracket.smul_apply, _root_.smul_apply, map_smul, Derivation.map_smul,
    ProjectiveGeneralLinear.eval_completedOperPoisson_coord, gradient_coord, Pi.single_eq_same, hD,
    HahnSeries.coeff_smul]
  rw [h]

/-- **The Drinfeld–Sokolov bracket in rank one.** If `ker (ad e)` is spanned by `e` and has the
basis `p () = e`, so that `q` is the coordinate of the Drinfeld–Sokolov normal form
`d + (f + q(t) ⊗ e) dt`, then the Drinfeld–Sokolov bracket for the form `κ` is `κ(f, e)⁻¹` times the
explicit bracket on the functions of `PGL₂`-opers. Such a basis exists if the Cartan subalgebra has
dimension one (`IsSl2Triple.exists_basis_ker_ad_e_of_finrank_cartan_eq_one`). -/
theorem drinfeldSokolovOperPoisson_eq_smul_completedOperPoisson
    (p : Basis Unit K (ad K 𝔤 e).ker) (hp : (p () : 𝔤) = e) :
    drinfeldSokolovOperPoisson c hκ hκ.isSymm_of_isKilling hκb t p =
      (κ f e)⁻¹ • ProjectiveGeneralLinear.completedOperPoisson K := by
  have hne : κ f e ≠ 0 := t.apply_f_e_ne_zero_of_ker_ad_e_le_span hκ
    ((map_ne_zero_iff κ hκb.injective).2 t.f_ne_zero)
    (by simpa only [Set.range_unique, PUnit.default_eq_unit, hp] using p.span_range_coe.ge)
  have hid : (operEnergyMomentumHom κ f fun l ↦ (p l : 𝔤)).comp
      (scaleEquiv (Units.mk0 _ hne)⁻¹).toAlgEquiv.toAlgHom = AlgHom.id K _ :=
    algHom_ext_of_continuous
      ((continuous_operEnergyMomentumHom ..).comp (scaleEquiv _).continuous) continuous_id
      fun ⟨⟩ j ↦ by simp [hp, smul_smul, hne]
  refine PoissonBracket.ext fun u v ↦ ?_
  have h := (isPoissonHom_operEnergyMomentumHom_comp_scaleEquiv c hκ hκb t p
    (m := Units.mk0 _ hne) rfl).map_apply u v
  rw [hid] at h
  simpa using h.symm

/-- **The normalized form.** In rank one, for the basis `p () = e` of `ker (ad e)`, if
`κ(2ρ^∨, 2ρ^∨) = 2`, as for the trace form of `sl₂`, the Drinfeld–Sokolov bracket is the explicit
bracket on the functions of `PGL₂`-opers. -/
theorem drinfeldSokolovOperPoisson_eq_completedOperPoisson
    (p : Basis Unit K (ad K 𝔤 e).ker) (hp : (p () : 𝔤) = e)
    (hh : κ (twoWeylVector (rootSystem H).flip b.flip : H)
      (twoWeylVector (rootSystem H).flip b.flip : H) = 2) :
    drinfeldSokolovOperPoisson c hκ hκ.isSymm_of_isKilling hκb t p =
      ProjectiveGeneralLinear.completedOperPoisson K := by
  have h := hκ.apply_lie_of_lie_eq_smul (t.lie_h_e_smul K) f
  rw [t.lie_e_f, hh] at h
  have h1 : κ f e = 1 := by
    have hef : κ e f = κ f e := hκ.isSymm_of_isKilling.eq _ _
    exact mul_left_cancel₀ two_ne_zero (by rw [← hef, ← h, mul_one])
  rw [drinfeldSokolovOperPoisson_eq_smul_completedOperPoisson c hκ hκb t p hp, h1, inv_one,
    one_smul]

end DrinfeldSokolov

end TauCeti.CurrentAlgebra
