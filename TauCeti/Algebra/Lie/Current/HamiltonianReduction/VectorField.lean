/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.HamiltonianReduction.Virasoro
public import TauCeti.Algebra.Lie.Oper.VectorField
import Mathlib.Algebra.CharZero.Infinite
import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Oper.VectorField
import TauCeti.Algebra.CharP.Two
import TauCeti.Algebra.Ring.Invertible

/-!
# The action of vector fields on opers is Hamiltonian

A Laurent vector field `a(t) ∂_t` acts on the functions of the Drinfeld–Sokolov coordinates `q` of
opers by the derivation `D_a`, `(D_a u)(q) = d/dε u(q + ε δ_a q)`
(`IsSl2Triple.operFunctionLieDeriv`). This file shows that `D_a` is a Hamiltonian derivation, for
every Laurent series `a`, and computes its Hamiltonian.

* In rank one, for the coordinate `q` of `d + (f + q(t) ⊗ e) dt`, the Hamiltonian is the linear
  function `H_a = Res(a q dt)`, and `D_a = {H_a, ·}` for the explicit bracket
  `TauCeti.ProjectiveGeneralLinear.completedOperPoisson` on functions of `PGL₂`-opers. This holds
  over every commutative `K`-algebra `R` in which `2` is invertible
  (`TauCeti.ProjectiveGeneralLinear.completedOperPoisson_residueFunctional`). The function `H_a` is
  `TauCeti.LaurentCoordinateAlgebra.residueFunctional`.
* For a split semisimple Lie algebra and a nondegenerate invariant form `κ`, the Hamiltonian for the
  Drinfeld–Sokolov bracket is `Res(a T dt)`, where `T = ∑ l, κ(f, p_l) q_l` is the energy–momentum
  series
  (`TauCeti.CurrentAlgebra.drinfeldSokolovOperPoisson_operEnergyMomentumHom_residueFunctional`).

The Hamiltonians do not form a Lie algebra of functions isomorphic to that of vector fields, but a
central extension:

`{H_a, H_b} = H_(a' b - a b') - (1/2) Res(b a''' dt)`

(`TauCeti.ProjectiveGeneralLinear.completedOperPoisson_residueFunctional_residueFunctional`). For
Laurent polynomials this is
`TauCeti.ProjectiveGeneralLinear.operPoisson_operFunctional_operFunctional`.

**Proof.** The value at `q` of `{u, ·}` is the derivative along the infinitesimal change of
coordinate for the gradient of `u` at `q`, by
`TauCeti.ProjectiveGeneralLinear.eval_completedOperPoisson_coord` and
`TauCeti.CurrentAlgebra.evalFirstOrder_eq_of_eq_operLieDeriv`. The function `Res(a q dt)` has the
constant gradient `a`.

## Main results

* `TauCeti.ProjectiveGeneralLinear.operCoordinatesLieDeriv_eq_operLieDeriv`: in rank one the
  infinitesimal change of coordinate is `a q' + 2 a' q - (1/2) a'''`.
* The theorems named above.

## References

* V. G. Drinfeld and V. V. Sokolov, *Lie algebras and equations of Korteweg–de Vries type*,
  J. Soviet Math. **30** (1985), 1975–2036.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. **103** (2007),
  §3.1.3, §4.2.3 and §8.3.
-/

public section

noncomputable section

open Module TrivSqZeroExt
open scoped TensorProduct LaurentSeries

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti

open LaurentCoordinateAlgebra CompletedLaurentSeries _root_.LieAlgebra _root_.LieAlgebra.IsKilling

/-! ### Rank one -/

namespace ProjectiveGeneralLinear

variable {K 𝔤 R : Type*} [Field K] [LieRing 𝔤] [LieAlgebra K 𝔤] [CommRing R] [Algebra K R]
  [Invertible (2 : R)] {h e f : 𝔤} (t : IsSl2Triple h e f)
  (p : Basis Unit K (ad K 𝔤 e).ker) (hp : (p () : 𝔤) = e)

include hp in
/-- **The infinitesimal change of coordinate in rank one.** If `ker (ad e)` has the basis
`p () = e`, then the coordinate `q` of `d + (f + q(t) ⊗ e) dt` changes along `a ∂_t` by
`a q' + 2 a' q - (1/2) a'''`. -/
theorem operCoordinatesLieDeriv_eq_operLieDeriv (a q : R⸨X⸩) :
    t.operCoordinatesLieDeriv p (relativeLaurentSeriesDerivation K R) a (fun _ ↦ q) () =
      operLieDeriv a q := by
  obtain hR | hR := subsingleton_or_nontrivial R
  · exact Subsingleton.elim _ _
  have : NeZero (2 : K) := ⟨fun h2 ↦ Invertible.ne_zero (2 : R) (two_eq_zero_of_algebra h2)⟩
  have hr : p.repr ⟨e, by simp⟩ () = 1 := by
    rw [show (⟨e, by simp⟩ : (ad K 𝔤 e).ker) = p () from Subtype.ext hp.symm, p.repr_self,
      Finsupp.single_eq_same]
  rw [t.operCoordinatesLieDeriv_apply_of_mem_eigenspace p _ (d := fun _ ↦ 1)
    (fun _ ↦ by rw [hp]; simpa using t.e_mem_eigenspace_ad_inv_two_smul), hr, one_smul,
    operLieDeriv_eq_relativeLaurentSeriesDerivation K, Algebra.smul_def, TauCeti.map_inv_ofNat]
  norm_num

include hp in
/-- **The action of vector fields on opers of rank one is Hamiltonian**: if `ker (ad e)` has the
basis `p () = e`, then the vector field `a ∂_t` acts on the functions of the coordinate `q` of
`d + (f + q(t) ⊗ e) dt` by `{H_a, ·}`, where `H_a = Res(a q dt)`. -/
theorem completedOperPoisson_residueFunctional (a : R⸨X⸩) :
    completedOperPoisson R (residueFunctional () a) = t.operFunctionLieDeriv p a := by
  refine derivation_ext_of_continuous
    ((continuous_completedOperPoisson R).comp (.prodMk_right _))
    (t.continuous_operFunctionLieDeriv p a) fun ⟨⟩ j ↦ ?_
  ext N : 1
  let _ : Invertible (2 : Stage Unit R N) :=
    invertibleTwoOfRingHom (algebraMap R (Stage Unit R N))
  have hq : genericTuple Unit R N = fun _ ↦ genericTuple Unit R N () := rfl
  have h₁ := eval_completedOperPoisson_coord (q := genericTuple Unit R N ())
    (residueFunctional () a) j
  have h₂ := congrArg snd
    (t.evalFirstOrder_operCoordinatesLieDeriv p a (genericTuple Unit R N) (coord () j))
  rw [evalFirstOrder_coord, hq, operCoordinatesLieDeriv_eq_operLieDeriv t p hp] at h₂
  rw [gradient_residueFunctional, Pi.single_eq_same] at h₁
  rw [← eval_genericTuple]
  exact h₁.trans (by simpa only [snd_add, snd_inl, snd_inr, zero_add] using h₂)

/-- **The Hamiltonians of vector fields form a central extension**: the functions
`H_a = Res(a q dt)` satisfy `{H_a, H_b} = H_(a' b - a b') - (1/2) Res(b a''' dt)`. -/
theorem completedOperPoisson_residueFunctional_residueFunctional (a b : R⸨X⸩) :
    completedOperPoisson R (residueFunctional () a) (residueFunctional () b) =
      residueFunctional () (relativeLaurentSeriesDerivation R R a * b -
        a * relativeLaurentSeriesDerivation R R b) -
          algebraMap R _ (⅟2 * (b * relativeLaurentSeriesDerivation R R
            (relativeLaurentSeriesDerivation R R (relativeLaurentSeriesDerivation R R a))).coeff
              (-1)) := by
  ext N : 1
  let _ : Invertible (2 : Stage Unit R N) :=
    invertibleTwoOfRingHom (algebraMap R (Stage Unit R N))
  set D := relativeLaurentSeriesDerivation R (Stage Unit R N)
  set q := genericTuple Unit R N ()
  let g := HahnSeries.mapAlgHom (Γ := ℤ) (Algebra.ofId R (Stage Unit R N))
  -- `g` extends the scalars of Laurent series from `R` to the stage.
  have hg (x : R⸨X⸩) (n : ℤ) : algebraMap R (Stage Unit R N) (x.coeff n) = (g x).coeff n := by
    simp [g, Algebra.ofId_apply]
  have hgD (x : R⸨X⸩) : g (relativeLaurentSeriesDerivation R R x) = D (g x) :=
    (relativeLaurentSeriesDerivation_mapAlgHom _ x).symm
  rw [← eval_genericTuple]
  refine (eval_completedOperPoisson (q := q) _ _).trans ?_
  -- Integrate `Res(b a q')` by parts.
  have hI := LaurentSeries.residuePairing_eq_neg_swap (Stage Unit R N) (g b * g a) q
  simp only [LaurentSeries.residuePairing_apply,
    ← relativeLaurentSeriesDerivation_apply R (Stage Unit R N)] at hI
  have key : g b * (g a * D q + 2 * (D (g a) * q) -
      HahnSeries.C ⅟(2 : Stage Unit R N) * D (D (D (g a)))) =
      (g b * g a * D q + q * D (g b * g a)) + (D (g a) * g b - g a * D (g b)) * q -
        HahnSeries.C ⅟(2 : Stage Unit R N) * (g b * D (D (D (g a)))) := by
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  have hR : eval (genericTuple Unit R N) ⟨N, isPoleBound_genericTuple Unit R N⟩
      (residueFunctional () (relativeLaurentSeriesDerivation R R a * b -
        a * relativeLaurentSeriesDerivation R R b)) =
      ((D (g a) * g b - g a * D (g b)) * q).coeff (-1) := by
    rw [eval_residueFunctional, LaurentSeries.residueProductPairing_apply, map_sub, map_mul,
      map_mul, ← hgD, ← hgD]
  simp only [gradient_residueFunctional, Pi.single_eq_same,
    LaurentSeries.residueProductPairing_apply, operLieDeriv_eq_relativeLaurentSeriesDerivation R,
    HahnSeries.invOf_ofNat]
  rw [key, map_sub, hR, AlgHom.commutes, map_mul (algebraMap R _),
    TauCeti.map_invOf_ofNat (algebraMap R _), hg, map_mul g, hgD, hgD, hgD, HahnSeries.coeff_sub,
    HahnSeries.coeff_add, HahnSeries.coeff_add, hI, neg_add_cancel, zero_add, HahnSeries.C_apply,
    HahnSeries.coeff_single_zero_mul]

end ProjectiveGeneralLinear

/-! ### Split semisimple Lie algebras -/

namespace CurrentAlgebra

/-- The function `Res(a T dt)` of the energy–momentum series `T = ∑ l, κ(f, p l) q l` is
`∑ l, κ(f, p l) Res(a q_l dt)`. -/
@[simp]
theorem operEnergyMomentumHom_residueFunctional {ν K 𝔤 : Type*} [CommRing K] [AddCommGroup 𝔤]
    [Module K 𝔤] [Fintype ν] (κ : LinearMap.BilinForm K 𝔤) (f : 𝔤) (p : ν → 𝔤) (a : K⸨X⸩) :
    operEnergyMomentumHom κ f p (residueFunctional () a) =
      ∑ l, κ f (p l) • residueFunctional l a := by
  have h := (hasSum_residueFunctional () a).map (operEnergyMomentumHom κ f p)
    (continuous_operEnergyMomentumHom κ f p)
  refine h.unique ?_
  have h' := hasSum_sum (s := Finset.univ) fun l _ ↦
    (hasSum_residueFunctional l a).const_smul (κ f (p l))
  refine h'.congr_fun fun j ↦ ?_
  rw [Function.comp_apply, map_smul, operEnergyMomentumHom_coord, Finset.smul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ smul_comm _ _ _

-- A Lie algebra with nondegenerate Killing form is finite-dimensional; this supplies the
-- finiteness instance that the Drinfeld–Sokolov bracket takes.
attribute [local instance] TauCeti.finite_of_isKilling

variable {ι ν K 𝔤 : Type*} [Field K] [CharZero K] [LieRing 𝔤] [LieAlgebra K 𝔤]
  [IsKilling K 𝔤] {H : LieSubalgebra K 𝔤} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H 𝔤] {b : (rootSystem H).Base} (c : Basis ι K 𝔤)
  {κ : LinearMap.BilinForm K 𝔤} (hκ : κ.lieInvariant 𝔤) (hκb : Function.Bijective κ)
  {e f : 𝔤}
  (t : IsSl2Triple ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤) e f) [Fintype ν]
  (p : Basis ν K (ad K 𝔤 e).ker)

/-- **The action of vector fields on opers is Hamiltonian.** For the Drinfeld–Sokolov bracket of a
nondegenerate invariant form `κ`, the vector field `a ∂_t` acts on the functions of the coordinates
`q` by `{Res(a T dt), ·}`, where `T = ∑ l, κ(f, p l) q l` is the energy–momentum series. -/
theorem drinfeldSokolovOperPoisson_operEnergyMomentumHom_residueFunctional (a : K⸨X⸩) :
    drinfeldSokolovOperPoisson c hκ hκ.isSymm_of_isKilling hκb t p
        (operEnergyMomentumHom κ f (fun l ↦ (p l : 𝔤)) (residueFunctional () a)) =
      t.operFunctionLieDeriv p a := by
  have hid (b : K⸨X⸩) : HahnSeries.mapAlgHom (Algebra.ofId K K) b = b := by ext; simp
  have := CharZero.infinite K
  refine Derivation.ext fun g ↦ ext_of_forall_eval_eq fun q hq ↦ ?_
  have h₁ := evalFirstOrder_eq_of_eq_operLieDeriv c hκ hκb t p (residueFunctional () a) g (q := q)
    (q' := t.operCoordinatesLieDeriv p (relativeLaurentSeriesDerivation K K) a q) (by
      rw [gradient_residueFunctional, Pi.single_eq_same, hid,
        t.sum_operCoordinatesLieDeriv_tmul p])
  have h₂ := t.evalFirstOrder_operCoordinatesLieDeriv p a q g
  rw [hid, h₁] at h₂
  simpa using congrArg snd h₂

end CurrentAlgebra

end TauCeti
