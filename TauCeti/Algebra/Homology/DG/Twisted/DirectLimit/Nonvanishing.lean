/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Grading
public import TauCeti.Algebra.Homology.DG.Twisted.DirectLimit.Vanishing
public import TauCeti.Algebra.Homology.DG.Twisted.SpectralSequence.TopColumn

import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import TauCeti.Algebra.MonoidAlgebra.Grading

/-!
# Direct limits of continuation systems whose indices escape downwards

Let `(𝒜, d)` be a differential graded algebra concentrated in cohomological degrees `≤ 0` and
`(ℳ, dM)` a differential graded right module over it. A continuation system
(`TauCeti.ContinuationSystem`) whose indices escape upwards has vanishing direct limit, for every
coefficient module (`TauCeti.ContinuationSystem.isZero_of_isColimit_homologyFunctor`), because
continuation maps never raise the index. This file shows that indices escaping downwards do not
have the same effect, even though the direct limit of the classical homology, which is the second
page of the colimit spectral sequence, still vanishes.

Let `u ∈ 𝒜⁻¹` be a cycle. The **system of powers** of `u` (`TauCeti.ContinuationSystem.powers`)
is the continuation system over `ℕ` with a single generator of index `-k` at the stage `k`, the
zero twisting cocycle at every stage, and the continuation cocycle `u ^ (l - k)` from the stage `k`
to the stage `l ≥ k`. The cohomology of the stage `k` in total degree `n` is `H^{n - k}(ℳ)`, and
the transition maps are right multiplication by the powers of `u`. So:

* its classical continuation maps vanish, because consecutive stages share no index; hence the
  direct limit of its classical homology vanishes
  (`TauCeti.ContinuationSystem.isZero_of_isColimit_indexClassicalHomologyFunctor_powers`), and so
  does every term of its colimit spectral sequence from `E₂` on
  (`TauCeti.ContinuationSystem.isZero_colimit_indexSpectralSequenceFunctor_page_X_powers`);
* if `α` is a homogeneous cycle of `ℳ` such that no `α · uʲ` is a boundary, the class of `α` at
  the stage `k` survives in the direct limit, which is therefore nonzero
  (`TauCeti.ContinuationSystem.not_isZero_of_isColimit_homologyFunctor_powers`).

The polynomial algebra `R[u]`, with `u` in degree `-1` and zero differential, acting on itself,
realizes the second case in every total degree
(`TauCeti.ContinuationSystem.not_isZero_of_isColimit_homologyFunctor_powers_addMonoidAlgebra`).
Its cohomology vanishes in positive degrees (`TauCeti.cohomologyGrading_addMonoidAlgebra_eq_bot`):
in homological grading its homology is bounded below. So a continuation system whose coefficients
have homology bounded below, and whose classical direct limit vanishes in every degree, can still
have a nonzero direct limit.

This bears on the convergence of the spectral sequence of symplectic homology with DG coefficients
(Theorem 3.49(ii) of Barraud–Damian–Humilière–Oancea) under its condition (A): the homology of the
coefficients is bounded below, and the classical symplectic homology with coefficients in each
`H_q` is bounded below uniformly in `q`. For the system of powers of `u` in `R[u]` both hold and
the second page of the colimit spectral sequence is zero, yet the direct limit is not. The index
filtration of the colimit is exhaustive but not bounded below, and its spectral sequence does not
converge. So convergence under condition (A) needs an input beyond the algebra of continuation
systems and bounds on their direct limits, such as bounds on the individual complexes.

## Main definitions

* `TauCeti.ContinuationSystem.powersCocycle`: the continuation cocycle `u ^ (l - k)`.
* `TauCeti.ContinuationSystem.powers`: the system of powers of a cycle `u` of degree `-1`.

## Main results

* `TauCeti.ContinuationSystem.isZero_of_isColimit_indexClassicalHomologyFunctor_powers`,
  `TauCeti.ContinuationSystem.isZero_colimit_indexSpectralSequenceFunctor_page_X_powers`: the
  direct limit of the classical homology and the colimit spectral sequence from `E₂` on vanish.
* `TauCeti.ContinuationSystem.not_isZero_of_isColimit_homologyFunctor_powers`: the direct limit is
  nonzero as soon as some cycle survives multiplication by every power of `u`.
* `TauCeti.ContinuationSystem.not_isZero_of_isColimit_homologyFunctor_powers_addMonoidAlgebra`:
  for `R[u]` acting on itself, the direct limit is nonzero in every degree.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §3.7, Theorem 3.49.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994, §5.5
  (convergence of the spectral sequence of a filtration that is not bounded below).
-/

public section

open CategoryTheory CategoryTheory.Limits MulOpposite

namespace TauCeti

universe uR uA uM uP

variable {R : Type uR} {A : Type uA} {M : Type uM}
  [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} (h : IsDGAlgebra 𝒜 d)
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ] {dM : M →ₗ[R] M}
  {u : A} (hu : u ∈ 𝒜 (-1)) (hdu : d u = 0)

namespace ContinuationSystem

section Powers

include h hu hdu in
/-- The **continuation cocycle of the system of powers** from the stage `k` to the stage `l ≥ k`:
the single entry `u ^ (l - k)`, of degree `k - l`, between the zero twisting cocycles on one
generator of index `-k` and one of index `-l`. It satisfies the continuation equation because `u`
is a cycle and the twisting cocycles vanish. -/
def powersCocycle {k l : ℕ} (hkl : k ≤ l) :
    ContinuationCocycle (0 : TwistingCocycle 𝒜 d PUnit.{uP + 1} fun _ ↦ -(k : ℤ))
      (0 : TwistingCocycle 𝒜 d PUnit.{uP + 1} fun _ ↦ -(l : ℤ)) where
  ν _ _ := u ^ (l - k)
  mem_graded _ _ := by
    convert SetLike.pow_mem_graded (l - k) hu using 2
    rw [smul_neg, nsmul_one, Nat.cast_sub hkl]
    ring
  continuation _ _ := by
    simp only [TwistingCocycle.zero_m, zero_mul, mul_zero, smul_zero, Finset.sum_const_zero,
      add_zero]
    exact (h.mem_cycles).1 (pow_mem ((h.mem_cycles).2 hdu) _)

@[simp]
theorem powersCocycle_ν {k l : ℕ} (hkl : k ≤ l) (x y : PUnit.{uP + 1}) :
    (powersCocycle.{uR, uA, uP} h hu hdu hkl).ν x y = u ^ (l - k) :=
  (rfl)

/-- The **system of powers** of a cycle `u` of degree `-1`: the continuation system over `ℕ` with a
single generator of index `-k` at the stage `k`, the zero twisting cocycle at every stage, and the
continuation cocycle `u ^ (l - k)` from the stage `k` to the stage `l ≥ k`
(`powersCocycle`). These compose strictly, `u ^ (l - k) * u ^ (m - l) = u ^ (m - k)`, and the
cocycle from a stage to itself is `u ^ 0 = 1`, the Kronecker cocycle. Its indices escape
downwards. -/
def powers : ContinuationSystem.{0, uR, uA, uP} 𝒜 d h ℕ where
  P _ := PUnit.{uP + 1}
  ind k _ := -(k : ℤ)
  m _ := 0
  ν _ _ hkl := powersCocycle h hu hdu hkl
  nonempty_refl _ := ⟨.ofEq (ContinuationCocycle.ext fun _ _ ↦ by simp)⟩
  nonempty_comp _ _ _ hij hjk := ⟨.ofEq (ContinuationCocycle.ext fun _ _ ↦ by
    simp only [ContinuationCocycle.comp_ν, Matrix.mul_apply, Matrix.of_apply, powersCocycle_ν,
      Finset.univ_unique, Finset.sum_singleton, ← pow_add]
    congr 1
    omega)⟩

/-- Every stage of the system of powers has a single generator. -/
noncomputable instance (k : ℕ) : Unique ((powers.{uR, uA, uP} h hu hdu).P k) :=
  inferInstanceAs (Unique PUnit.{uP + 1})

theorem powers_P (k : ℕ) : (powers.{uR, uA, uP} h hu hdu).P k = PUnit.{uP + 1} :=
  (rfl)

@[simp]
theorem powers_ind (k : ℕ) (x : (powers.{uR, uA, uP} h hu hdu).P k) :
    (powers h hu hdu).ind k x = -(k : ℤ) :=
  (rfl)

@[simp]
theorem powers_m (k : ℕ) : (powers.{uR, uA, uP} h hu hdu).m k = 0 :=
  (rfl)

@[simp]
theorem powers_ν_ν {k l : ℕ} (hkl : k ≤ l) (x : (powers.{uR, uA, uP} h hu hdu).P k)
    (y : (powers.{uR, uA, uP} h hu hdu).P l) :
    ((powers h hu hdu).ν hkl).ν x y = u ^ (l - k) :=
  (rfl)

/-- Consecutive stages of the system of powers share no index. -/
theorem powers_ind_ne (k : ℕ) (x : (powers.{uR, uA, uP} h hu hdu).P k)
    (y : (powers.{uR, uA, uP} h hu hdu).P (k + 1)) :
    (powers h hu hdu).ind k x ≠ (powers h hu hdu).ind (k + 1) y := by
  simp only [powers_ind]
  omega

/-! ### The classical direct limit vanishes -/

variable (hM : IsDGRightModule h ℳ dM) (h𝒜 : ∀ n, 0 < n → 𝒜 n = ⊥)

/-- **The classical direct limit of the system of powers vanishes**: consecutive stages share no
index, so the classical continuation maps vanish, and every colimit of the classical homology of
the system of powers is zero, in every bidegree. -/
theorem isZero_of_isColimit_indexClassicalHomologyFunctor_powers (k q : ℤ)
    {c : Cocone ((powers.{uR, uA, uP} h hu hdu).indexClassicalHomologyFunctor hM h𝒜 k q)}
    (hc : IsColimit c) : IsZero c.pt :=
  (powers h hu hdu).isZero_of_isColimit_indexClassicalHomologyFunctor hM h𝒜
    (fun i ↦ ⟨i + 1, Nat.le_succ i, powers_ind_ne h hu hdu i⟩) k q hc

/-- **The colimit spectral sequence of the system of powers vanishes from `E₂` on**: every term of
every page from the second (page `3` in Mathlib's numbering) of the colimit of its index spectral
sequences is zero. -/
theorem isZero_colimit_indexSpectralSequenceFunctor_page_X_powers
    [HasColimitsOfShape ℕ (ModuleCat.{max uP uM} R)]
    [HasExactColimitsOfShape ℕ (ModuleCat.{max uP uM} R)] (r : ℤ) (hr : 3 ≤ r) (pq : ℤ × ℤ) :
    IsZero (((colimit ((powers.{uR, uA, uP} h hu hdu).indexSpectralSequenceFunctor hM h𝒜)).page
      r hr).X pq) :=
  (powers h hu hdu).isZero_colimit_indexSpectralSequenceFunctor_page_X hM h𝒜
    (fun i ↦ ⟨i + 1, Nat.le_succ i, powers_ind_ne h hu hdu i⟩) r hr pq

/-! ### The direct limit need not vanish -/

/-- The cycle of the stage `k` of the system of powers in total degree `n` whose single
coefficient is the cycle `α` of `ℳ`. -/
private noncomputable def powersChain {n : ℤ} {k : ℕ} {α : M} (hα : α ∈ ℳ (n - k)) :
    (((powers.{uR, uA, uP} h hu hdu).m k).twistedCochainComplex dM hM).X n :=
  (twistedCochainComplexXEquiv ((powers h hu hdu).m k).mem_graded
    ((powers h hu hdu).m k).twisting hM n).symm
    ⟨fun _ ↦ α, (mem_twistedTotalGrading_iff).2 fun _ ↦ by simpa [← sub_eq_add_neg] using hα⟩

private theorem twistedCochainComplexXEquiv_powersChain {n : ℤ} {k : ℕ} {α : M}
    (hα : α ∈ ℳ (n - k)) :
    (twistedCochainComplexXEquiv ((powers.{uR, uA, uP} h hu hdu).m k).mem_graded
      ((powers h hu hdu).m k).twisting hM n (powersChain h hu hdu hM hα) :
        (powers h hu hdu).P k → M) = fun _ ↦ α := by
  simp [powersChain]

private theorem d_powersChain {n : ℤ} {k : ℕ} {α : M} (hα : α ∈ ℳ (n - k)) (hdα : dM α = 0) :
    ((((powers.{uR, uA, uP} h hu hdu).m k).twistedCochainComplex dM hM).d n (n + 1)).hom
      (powersChain h hu hdu hM hα) = 0 := by
  rw [twistedCochainComplex_d_eq_zero_iff _ _ _ rfl,
    twistedCochainComplexXEquiv_powersChain]
  funext y
  simp [hdα]

/-- The class at the stage `k` of the system of powers, in total degree `n`, of the cycle `α` of
`ℳ`. -/
private noncomputable def powersClass {n : ℤ} {k : ℕ} {α : M} (hα : α ∈ ℳ (n - k))
    (hdα : dM α = 0) : ((powers.{uR, uA, uP} h hu hdu).homologyFunctor hM n).obj k :=
  (((powers h hu hdu).m k).twistedCochainComplex dM hM).homologyπ n
    ((((powers h hu hdu).m k).twistedCochainComplex dM hM).moduleCatCyclesMk
      (powersChain h hu hdu hM hα) (n + 1) (by simp) (d_powersChain h hu hdu hM hα hdα))

/-- No transition map of the system of powers kills the class of a cycle `α` none of whose products
`α · uʲ` is a boundary: at the stage `l`, the component of its image at the generator is the class
of `α · u ^ (l - k)` in `H(ℳ)`. -/
private theorem homologyFunctor_map_powersClass_ne_zero {n : ℤ} {k l : ℕ} {α : M}
    (hα : α ∈ ℳ (n - k)) (hdα : dM α = 0)
    (hαu : ∀ j : ℕ, op (u ^ j) • α ∉ LinearMap.range dM) (g : k ⟶ l) :
    ((powers.{uR, uA, uP} h hu hdu).homologyFunctor hM n).map g
      (powersClass h hu hdu hM hα hdα) ≠ 0 := by
  intro hg
  have hq : ∀ x, (powers.{uR, uA, uP} h hu hdu).ind l x ≤ (-(l : ℤ) - 1) + 1 :=
    fun x ↦ ((powers_ind h hu hdu l x).trans (by ring)).le
  -- The image of the class is the class of the image of the cycle under the continuation map.
  have hcls : (((powers h hu hdu).m l).twistedCochainComplex dM hM).homologyπ n
      ((((powers h hu hdu).m l).twistedCochainComplex dM hM).moduleCatCyclesMk
        (((((powers h hu hdu).ν (leOfHom g)).continuationHom hM).f n).hom
          (powersChain h hu hdu hM hα)) (n + 1) (by simp)
        (by rw [HomologicalComplex.Hom.comm_apply, d_powersChain h hu hdu hM hα hdα, map_zero])) =
        0 :=
    (HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk _ _ _ _ _).symm.trans hg
  have h0 := (((powers h hu hdu).m l).topComponentCohomology_homologyπ_eq_zero_iff dM hM hq
    ⟨default, (powers_ind h hu hdu l _).trans (by ring)⟩ _ _).1
    (by rw [hcls, map_zero])
  refine hαu (l - k) ?_
  convert h0 using 1
  rw [ContinuationCocycle.continuationHom_f_apply, twistedCochainComplexXEquiv_powersChain,
    continuationMap_apply, Fintype.sum_unique, powers_ν_ν]

/-- **The direct limit of the system of powers need not vanish.** Let `α ∈ ℳ^{n - k}` be a cycle
such that no `α · uʲ` is a boundary. Then the class of `α` at the stage `k` survives every
transition map, so every colimit of the cohomology of the system of powers in total degree `n` is
nonzero. The direct limit of the classical homology vanishes nevertheless
(`isZero_of_isColimit_indexClassicalHomologyFunctor_powers`). -/
theorem not_isZero_of_isColimit_homologyFunctor_powers
    [PreservesColimitsOfShape ℕ (forget (ModuleCat.{max uP uM} R))] {n : ℤ} {k : ℕ} {α : M}
    (hα : α ∈ ℳ (n - k)) (hdα : dM α = 0) (hαu : ∀ j : ℕ, op (u ^ j) • α ∉ LinearMap.range dM)
    {c : Cocone ((powers.{uR, uA, uP} h hu hdu).homologyFunctor hM n)} (hc : IsColimit c) :
    ¬ IsZero c.pt := by
  have : PreservesColimit ((powers.{uR, uA, uP} h hu hdu).homologyFunctor hM n) (forget _) :=
    PreservesColimitsOfShape.preservesColimit
  intro hzero
  obtain ⟨l, f, g, hfg⟩ := (Concrete.isColimit_rep_eq_iff_exists _ hc
    (powersClass h hu hdu hM hα hdα) (0 : ((powers h hu hdu).homologyFunctor hM n).obj k)).1
    (@Subsingleton.elim _ (ModuleCat.isZero_iff_subsingleton.1 hzero) _ _)
  exact homologyFunctor_map_powersClass_ne_zero h hu hdu hM hα hdα hαu f
    (hfg.trans (map_zero _))

end Powers

end ContinuationSystem

/-! ### The polynomial algebra `R[u]` acting on itself -/

section AddMonoidAlgebra

variable (R : Type uR) [CommRing R]

/-- The grading of the polynomial algebra `R[ℕ]` that places its generator `u = single 1 1` in
degree `-1`, so that `uʲ` has degree `-j`. -/
local notation "𝒰" =>
  AddMonoidAlgebra.gradeBy R (DFunLike.coe (-(Nat.castAddMonoidHom ℤ) : ℕ →+ ℤ))

/-- **The cohomology of `R[u]` vanishes in positive degrees**: with zero differential the
cohomology of `R[u]` acting on itself is `R[u]` itself, concentrated in degrees `≤ 0`. In
homological grading, the homology of these coefficients is bounded below, as in condition (A) of
Theorem 3.49(ii) of Barraud–Damian–Humilière–Oancea. -/
theorem cohomologyGrading_addMonoidAlgebra_eq_bot {p : ℤ} (hp : 0 < p) :
    (isDGAlgebra_zero 𝒰).isDGRightModule.cohomologyGrading p = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx ↦ ?_
  obtain ⟨z, hz, rfl⟩ := (isDGAlgebra_zero 𝒰).isDGRightModule.mem_cohomologyGrading.1 hx
  have hbot : 𝒰 p = ⊥ := AddMonoidAlgebra.gradeBy_eq_bot R fun m ↦ by
    simp only [AddMonoidHom.neg_apply, Nat.coe_castAddMonoidHom]
    omega
  rw [hbot, Submodule.mem_bot] at hz
  rw [show z = 0 from Subtype.ext hz, Submodule.Quotient.mk_zero]

/-- **The direct limit of the system of powers of `u` in `R[u]` is nonzero in every degree.** Let
`R` be a nontrivial commutative ring and `R[u] = R[ℕ]` the polynomial algebra with `u` in degree
`-1` and zero differential, acting on itself. Every colimit of the cohomology of the system of
powers of `u` is nonzero, in every total degree `n`: the class of `u^{k - n}` at the stage
`k = max n 0` survives, because no `u^{k - n + j}` is zero. Yet the cohomology of the coefficients
vanishes in positive degrees (`cohomologyGrading_addMonoidAlgebra_eq_bot`) and the direct limit of
the classical homology vanishes in every bidegree
(`ContinuationSystem.isZero_of_isColimit_indexClassicalHomologyFunctor_powers`, since `R[u]` is
concentrated in degrees `≤ 0` by `AddMonoidAlgebra.gradeBy_eq_bot`). -/
theorem ContinuationSystem.not_isZero_of_isColimit_homologyFunctor_powers_addMonoidAlgebra
    [Nontrivial R] (n : ℤ)
    {c : Cocone ((powers.{uR, uR, uR} (isDGAlgebra_zero 𝒰)
      (AddMonoidAlgebra.single_mem_gradeBy _ 1 1) (LinearMap.zero_apply _)).homologyFunctor
        (isDGAlgebra_zero 𝒰).isDGRightModule n)}
    (hc : IsColimit c) : ¬ IsZero c.pt := by
  -- Forgetting the module structure preserves filtered colimits indexed by `ℕ`.
  have := preservesSmallestFilteredColimits_of_preservesFilteredColimits (forget (ModuleCat.{uR} R))
  refine ContinuationSystem.not_isZero_of_isColimit_homologyFunctor_powers _ _ _ _ (k := n.toNat)
    (α := AddMonoidAlgebra.single (n.toNat - n).toNat 1) ?_ (LinearMap.zero_apply _) ?_ hc
  · convert AddMonoidAlgebra.single_mem_gradeBy (R := R)
      (DFunLike.coe (-(Nat.castAddMonoidHom ℤ) : ℕ →+ ℤ)) (n.toNat - n).toNat 1 using 2
    simp only [AddMonoidHom.neg_apply, Nat.coe_castAddMonoidHom]
    omega
  · intro j hj
    rw [LinearMap.range_zero, Submodule.mem_bot, op_smul_eq_mul, AddMonoidAlgebra.single_pow,
      AddMonoidAlgebra.single_mul_single, one_pow, mul_one, AddMonoidAlgebra.single_eq_zero] at hj
    exact one_ne_zero hj

end AddMonoidAlgebra

end TauCeti
